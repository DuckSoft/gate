# services.gate.virtualHosts ties routes, identities and certificates to listeners.
{ lib, cfg, gateLib, acme, ts, routes, allowedPolicy, }:
let
  inherit (lib) types;
  inherit (gateLib) collection req opt sub privatePath optionalText list text flag rule mapRules;
  hostName = s: builtins.match "[a-z0-9]([a-z0-9.-]*[a-z0-9])?" s != null;
in
{
  options.virtualHosts =
    gateLib.section (import ./manual.nix) (collection
      {
        listeners = req (types.listOf types.str) "Names of the listeners that serve this host. Combining HTTP and HTTPS requires forceSSL.";
        publicOrigin = req types.str "Canonical scheme and hostname, including any nonstandard public port, without a trailing slash. Used for redirects, origin checks and OIDC callbacks.";
        access = req types.str "Default policy for all routes on this host. Use `public` or the name of an access policy.";
        serverAliases = list "Alternate hostnames that redirect to the canonical origin. The TLS certificate must cover these names too.";
        forceSSL = flag "Redirect requests on the host's HTTP listeners to its HTTPS origin.";
        redirectUnsafeMethods = flag "Also redirect methods other than GET and HEAD for aliases and HTTP upgrades. Otherwise Gate rejects them with 403.";
        httpRedirectStatus = opt (types.enum [
          301
          302
          307
          308
        ]) 308 "Status code for canonical host and HTTP-to-HTTPS redirects.";
        tls.enableACME = flag "Declare a NixOS ACME certificate for this host and its aliases using DNS-01 when a DNS provider is set, otherwise HTTP-01 on an existing HTTP port 80 listener. Renewal reloads Gate.";
        tls.useACMEHost = optionalText "Use an existing security.acme.certs entry covering this host and aliases. Gate subscribes to renewals without changing the domains or challenge method.";
        tls.tailscale = flag "Fetch a certificate for this node’s MagicDNS name from tailscaled. Enable Tailscale HTTPS certificates first. Listener selection is independent.";
        tls.files = opt (types.nullOr (sub {
          fullchainFile = req types.str "PEM file containing the leaf certificate followed by its intermediate certificates.";
          keyFile = req privatePath "Absolute path outside the Nix store to the matching PEM private key.";
          readGroup = optionalText "Group that grants the Gate service read access to the certificate and private key.";
        })) null "Explicit certificate and key files for HTTPS when using an external certificate manager.";
        tls.trustBundleFile = text "PEM trust roots for validating this host's certificate at load time. Empty uses system roots.";
        routing.tablePrefixes = list "Compile these path subtrees as DFA tables instead of native Rust branches. / selects the whole host. /api covers /api and its descendants, never /apiary. No location declaration is required. If a host's native selector exceeds the size limit, the build fails and suggests this option.";
        locations = opt (types.attrsOf (types.submodule routes.location)) { } "Routes keyed by literal path. Gate tries exact matches, then patterns, then the longest matching segment prefix.";
        patterns =
          opt (types.listOf (sub routes.pattern)) [ ]
            "Regex routes tested in list order. The first eligible match wins. Each pattern supports the same actions as a location.";
      }
      "Sites keyed by lowercase canonical hostname. Each host selects listeners, an access policy and routes.");

  checks = mapRules cfg.virtualHosts (
    n: h:
    let
      tls = builtins.any (l: (cfg.listeners.${l}.protocol or "") == "https") h.listeners;
      http = builtins.any (l: (cfg.listeners.${l}.protocol or "") == "http") h.listeners;
      cert = acme.${n} or { };
      sources = lib.optional h.tls.enableACME "acme" ++ lib.optional h.tls.tailscale "tailscale" ++ builtins.filter (x: x != null) [
        h.tls.files
        h.tls.useACMEHost
      ];
      ps = map (routes.access h) ((builtins.attrValues h.locations) ++ h.patterns);
      providers = lib.unique (
        map (
          p:
          let
            a = cfg.accessPolicies.${p} or { };
          in
          if (a.forwardAuth or null) != null then { forward = true; } else { oidc = a.oidc.provider or ""; }
        ) (builtins.filter (p: p != "public") ps)
      );
    in
    [
      (rule (
        builtins.all (
          p:
          routes.validPath p
          && (p == "/" || !lib.hasSuffix "/" p)
          && builtins.match "[^[:space:][:cntrl:]]+" p != null
          && !lib.hasInfix "#" p
        ) h.routing.tablePrefixes
      ) "virtualHosts.${n}.routing.tablePrefixes requires segment paths without whitespace or a trailing slash, or /")
      (rule (
        builtins.all hostName ([ n ] ++ h.serverAliases)
        && builtins.match ("(http|https)://" + lib.escapeRegex n + "(:[0-9]+)?") h.publicOrigin != null
      ) "virtualHosts.${n}.publicOrigin or hostname invalid")
      (rule (
        h.listeners != [ ] && builtins.all (l: builtins.hasAttr l cfg.listeners) h.listeners
      ) "virtualHosts.${n}.listeners invalid")
      (rule (
        builtins.length sources == (if tls then 1 else 0)
      ) "virtualHosts.${n}.tls needs one source for HTTPS")
      (rule (!h.tls.enableACME || (
        (cert.listenHTTP or null) == null && (cert.s3Bucket or null) == null
        && (if (cert.dnsProvider or null) != null then
          cert.dnsProvider != "" && cert.webroot == null
        else
          (cert.webroot or null) != null && lib.hasPrefix "/" cert.webroot
          && builtins.all (d: !(lib.hasPrefix "*." d)) cert.extraDomainNames
          && builtins.any (l: (cfg.listeners.${l}.protocol or "") == "http"
            && cfg.listeners.${l}.port == 80) h.listeners)
      )) "virtualHosts.${n}.tls.enableACME requires an ACME dnsProvider or an HTTP listener on port 80 with a webroot for HTTP-01. Wildcards require DNS-01")
      (rule (!h.tls.enableACME || (
        (cert.domain or null) == n && (cert.csr or null) == null
        && builtins.all (alias: builtins.elem alias (cert.extraDomainNames or [ ])) h.serverAliases
      )) "virtualHosts.${n}.tls.enableACME requires the host domain and aliases. Use tls.useACMEHost for a custom certificate")
      (rule (
        h.tls.useACMEHost == null || builtins.hasAttr h.tls.useACMEHost acme
      ) "virtualHosts.${n}.tls.useACMEHost references unknown certificate")
      (rule (
        !h.tls.tailscale || (
          ts.enable && h.serverAliases == [ ] && lib.hasSuffix ".ts.net" n
          && builtins.stringLength "gate-tailscale-certs@${n}.service" <= 255
          && builtins.all (label: builtins.match "[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?" label != null) (lib.splitString "." n)
        )
      ) "virtualHosts.${n}.tls.tailscale requires services.tailscale.enable, a .ts.net hostname and no aliases")
      (rule (
        allowedPolicy h.access && builtins.length providers <= 1
      ) "virtualHosts.${n}.access invalid or mixes providers")
      (rule (
        (lib.hasPrefix "https://" h.publicOrigin == tls)
        && (!http || !tls || h.forceSSL)
        && (providers == [ ] || tls)
      ) "virtualHosts.${n} scheme and listener mismatch")
    ]
    ++ routes.checks n h
  );
}
