# services.gate.listeners uses resolved bindings for socket checks and firewall rules.
{ lib, cfg, gateLib, listeners, timeouts, }:
let
  inherit (lib) types;
  inherit (gateLib) collection opt req list flag rule mapRules;
  endpoints = lib.concatMap (
    l: map (addr: {
      inherit (l) interfaces port;
      ipv6 = lib.hasInfix ":" addr;
      address = addr;
    }) l.normalized
  ) (builtins.attrValues listeners);
  wildcard = e: builtins.elem e.address [ "0.0.0.0" "0:0:0:0:0:0:0:0" ];
  conflicts = a: b:
    a.port == b.port && a.ipv6 == b.ipv6
    && (a.address == b.address || wildcard a || wildcard b)
    && (a.interfaces == [ ] || b.interfaces == [ ] || lib.intersectLists a.interfaces b.interfaces != [ ]);
  opened = builtins.filter (l: l.openFirewall) (builtins.attrValues listeners);
  firewallPorts = ls: {
    allowedTCPPorts = map (l: l.port) ls;
    allowedUDPPorts = map (l: l.port) (builtins.filter (l: l.http3) ls);
  };
in
{
  options.defaults.listener = timeouts.listener.defaults;
  options.listeners = gateLib.section { title = "Listeners"; } (collection (timeouts.listener.options // {
    transport = opt types.str "ip"
      "Use ip, tailscale, yggdrasil or the name of a services.gate.transports entry. For Nebula, define a named transport with type nebula.";
    interfaces = list "Limit IP sockets to these Linux interfaces. An empty list accepts all interfaces. Omit for other transports.";
    addresses = list "IPv4 or IPv6 addresses without brackets. Required for ip. Other transports supply their own addresses.";
    requiredForReadiness = flag "Wait for all interfaces on a device-bound IP listener or preset before notifying systemd. By default retry in the background. For named transports set this on the transport instead. Unscoped IP listeners are always required.";
    port = req types.port "TCP port to listen on. HTTP/3 also uses this port over UDP.";
    protocol = req (types.enum [
      "http"
      "https"
    ]) "Accept plain HTTP or serve HTTPS with certificates supplied by the virtual hosts.";
    openFirewall = flag "Open TCP and, for HTTP/3, UDP in the NixOS firewall. Scoped listeners open ports only on their interfaces.";
    http3 = flag "Accept HTTP/3 over QUIC and advertise it to clients of this HTTPS listener.";
    redirectPlainHTTP = flag "Redirect plain HTTP requests arriving on this HTTPS port to the canonical origin with status 307.";
    compressionLevel =
      opt (types.ints.between 0 9) 0
        "Response compression level from 0 to 9. Zero disables compression.";
  }) "Named sockets shared by virtual hosts. Overlapping addresses and ports require disjoint interfaces.");

  checks = [
    (rule (builtins.all (
      a: builtins.length (builtins.filter (conflicts a) endpoints) == 1
    ) endpoints) "listeners overlap on the same address, port and interface")
  ]
  ++ mapRules cfg.listeners timeouts.listener.checks
  ++ mapRules listeners (
    n: l:
    let
      names = lib.concatLists (
        lib.mapAttrsToList (
          k: h: lib.optionals (builtins.elem n h.listeners) ([ k ] ++ h.serverAliases)
        ) cfg.virtualHosts
      );
    in
    [
      (rule (
        !(l.http3 || l.redirectPlainHTTP) || l.protocol == "https"
      ) "listeners.${n}.http3 requires TLS")
      (rule (names != [ ]) "listeners.${n} needs a host")
      (rule (names == lib.unique names) "listeners.${n} has duplicate hostnames")
    ]
  );

  lowPorts = builtins.any (e: e.port < 1024) endpoints;
  firewall = firewallPorts (builtins.filter (l: l.interfaces == [ ]) opened) // {
    interfaces = lib.genAttrs (lib.unique (lib.concatMap (l: l.interfaces) opened)) (
      dev: firewallPorts (builtins.filter (l: builtins.elem dev l.interfaces) opened)
    );
  };
}
