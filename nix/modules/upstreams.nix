# services.gate.upstreams owns backend pools and their inherited timeouts.
{ lib, cfg, gateLib, timeouts, }:
let
  inherit (lib) types;
  inherit (gateLib) collection req opt sub optionalText text rule mapRules;
in
{
  options.defaults.upstream = timeouts.upstream.defaults;
  options.upstreams = gateLib.section { title = "Upstreams"; } (collection (timeouts.upstream.options // {
    endpoints = req (types.listOf (sub {
      address = optionalText "Backend hostname or IP address, without a scheme or port.";
      port = opt (types.nullOr types.port) null "TCP port of this backend.";
      unix = optionalText "Absolute path to a Unix socket serving plain HTTP. Omit address and port.";
    })) "Backend addresses in round-robin order. Specify either address and port or a Unix socket.";
    protocol = opt (types.enum [
      "http"
      "https"
    ]) "http" "Protocol for connections from Gate to this pool, independent of the public listener.";
    tls.serverName = text "Name used for TLS SNI and certificate verification. Required for HTTPS and empty for HTTP.";
    tls.caFile = text "PEM trust bundle for the upstream. Empty uses the default trust roots.";
    hostHeader = text "Host header sent to the backend. Empty preserves the client request authority.";
  }) "Named backend pools referenced by proxyTo.");

  checks = mapRules cfg.upstreams timeouts.upstream.checks
    ++ mapRules cfg.upstreams (
      n: u: [
        (rule (
          u.endpoints != [ ]
          && builtins.all (
            e:
            if e.unix != null then
              lib.hasPrefix "/" e.unix && e.address == null && e.port == null && u.protocol == "http"
            else
              e.address != null && e.port != null
          ) u.endpoints
        ) "upstreams.${n}.endpoints invalid")
        (rule (
          (u.protocol == "https") == (u.tls.serverName != "")
        ) "upstreams.${n}.tls.serverName required precisely for HTTPS")
      ]
    );
}
