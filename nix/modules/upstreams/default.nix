# services.gate.upstreams owns backend pools and their inherited timeouts.
{ lib, config, cfg, gateLib, timeouts, groups }:
let
  inherit (lib) types;
  inherit (gateLib) collection req opt sub optionalText text rule mapRules;
  socket = import ./systemd-socket.nix { inherit lib config groups; };
  resolve = protocol: e:
    if e.systemdSocket != null then
      if e.address != null || e.port != null || e.unix != null || protocol != "http" then
        { error = "systemdSocket requires plain HTTP and excludes address, port and unix"; }
      else socket e.systemdSocket
    else if e.unix != null then
      if lib.hasPrefix "/" e.unix && e.address == null && e.port == null && protocol == "http" then e
      else { error = "unix requires an absolute path, plain HTTP and no address or port"; }
    else if e.address == null || e.port == null then
      { error = "requires address and port, unix or systemdSocket"; }
    else e;
  resolved = lib.mapAttrs (_: u: map (resolve u.protocol) u.endpoints) cfg.upstreams;
in
{
  upstreams = lib.mapAttrs (n: u: u // { endpoints = resolved.${n}; }) cfg.upstreams;
  socketUnits = lib.unique (lib.concatMap (endpoints:
    map (e: e.socketUnit) (lib.filter (e: e ? socketUnit) endpoints)
  ) (builtins.attrValues resolved));

  options.defaults.upstream = timeouts.upstream.defaults;
  options.upstreams = gateLib.section (import ./manual.nix) (collection (timeouts.upstream.options // {
    endpoints = req (types.listOf (sub {
      address = optionalText "Backend hostname or IP address, without a scheme or port.";
      port = opt (types.nullOr types.port) null "TCP port of this backend.";
      unix = optionalText "Absolute path to a Unix socket serving plain HTTP. Omit address and port.";
      systemdSocket = optionalText "Name of an enabled systemd.sockets entry without the .socket suffix. Gate connects to its single Unix stream socket over plain HTTP. Omit address, port and unix.";
    })) "Backend addresses in round-robin order. Specify address and port, unix, or systemdSocket.";
    protocol = opt (types.enum [
      "http"
      "https"
    ]) "http" "Protocol for connections from Gate to this pool, independent of the public listener.";
    tls.serverName = text "Name used for TLS SNI and certificate verification. Required for HTTPS and empty for HTTP.";
    tls.caFile = text "PEM trust bundle for the upstream. Empty uses the default trust roots.";
    hostHeader = text "Host header sent to the backend. Empty preserves the client request authority.";
    credentials = collection {
      file = req gateLib.privatePath "Absolute path to a credential file outside the Nix store. Loaded at startup via systemd LoadCredential when referenced by a route.";
    } "Named secret credentials scoped to this upstream pool. Only credentials referenced by a proxy route are mounted into the service.";
  }) "Named backend pools referenced by proxyTo.");

  checks = mapRules cfg.upstreams timeouts.upstream.checks
    ++ mapRules cfg.upstreams (
      n: u: [
        (rule (u.endpoints != [ ]) "upstreams.${n}.endpoints must not be empty")
        (rule (
          (u.protocol == "https") == (u.tls.serverName != "")
        ) "upstreams.${n}.tls.serverName required precisely for HTTPS")
      ] ++ lib.imap0 (i: e:
        rule (!(e ? error)) "${lib.showOption [ "upstreams" n "endpoints" ]}[${toString i}] ${e.error or ""}"
      ) resolved.${n}
      ++ lib.mapAttrsToList (k: c:
        rule (k != "" && !(lib.hasPrefix "${builtins.storeDir}/" c.file))
          "upstreams.${n}.credentials.${lib.showOption [ k ]} requires a non-empty name and a runtime path outside the Nix store"
      ) u.credentials
    );
}
