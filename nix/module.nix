{
  config,
  lib,
  pkgs,
  gateCrane,
  ...
}:
let
  inherit (lib) mkOption types mkIf;
  cfg = config.services.gate;
  opt =
    type: default: description:
    mkOption { inherit type default description; };
  req = type: description: mkOption { inherit type description; };
  sub = options: types.submodule { inherit options; };
  collection = opts: opt (types.attrsOf (sub opts)) { };
  list = opt (types.listOf types.str) [ ];
  flag = opt types.bool false;
  text = opt types.str "";
  optionalText = opt (types.nullOr types.str) null;
  # Record presence only. Even an explicit null should get the migration hint.
  removedOption = lib.types.mkOptionType {
    name = "removed option";
    emptyValue.value = false;
    merge = _: _: true;
  };

  claimsPolicy = import ./claims.nix { inherit lib; };
  timeouts = import ./timeouts.nix { inherit lib cfg rule removedOption; };
  duration = opt timeouts.duration;
  privatePath = types.addCheck types.str (
    s:
    lib.hasPrefix "/" s
    && !(lib.hasPrefix "/nix/store/" s)
    && !(builtins.hasContext s)
    && builtins.match "[^[:cntrl:]]+" s != null
  );
  ident = s: builtins.match "[a-zA-Z0-9_-]+" s != null;
  hostName = s: builtins.match "[a-z0-9]([a-z0-9.-]*[a-z0-9])?" s != null;
  hosts = builtins.attrValues cfg.virtualHosts;
  acme = config.security.acme.certs;
  routes = import ./routes.nix {
    inherit lib cfg opt req sub flag text list optionalText rule allowedPolicy;
  };
  rule = assertion: message: {
    inherit assertion;
    message = "services.gate." + message;
  };
  mapRules = attrs: f: lib.concatLists (lib.mapAttrsToList f attrs);
  ts = config.services.tailscale;
  tailscaleCertDirectory = name: "/var/lib/gate-tailscale/${name}";
  bindings = import ./transports.nix { inherit lib config cfg rule; };
  inherit (bindings) listeners;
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
  allowedPolicy = p: p == "public" || builtins.hasAttr p cfg.accessPolicies;
  checks = [
    (rule (
      cfg.listeners != { } && cfg.virtualHosts != { }
    ) "enable requires listeners and virtualHosts")
    (rule (builtins.all (
      a: builtins.length (builtins.filter (conflicts a) endpoints) == 1
    ) endpoints) "listeners overlap on the same address, port and interface")
  ]
  ++ bindings.checks
  ++ mapRules cfg.listeners timeouts.listener.checks
  ++ mapRules cfg.upstreams timeouts.upstream.checks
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
  )
  ++ mapRules cfg.virtualHosts (
    n: h:
    let
      tls = builtins.any (l: (cfg.listeners.${l}.protocol or "") == "https") h.listeners;
      http = builtins.any (l: (cfg.listeners.${l}.protocol or "") == "http") h.listeners;
      sources = lib.optional h.tls.tailscale "tailscale" ++ builtins.filter (x: x != null) [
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
  )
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
  )
  ++ mapRules cfg.signedLinks (n: _: [ (rule (ident n) "signedLinks.${n} invalid name") ])
  ++ mapRules cfg.oidc.providers (
    n: p: [
      (rule (
        ident n && lib.hasPrefix "https://" p.issuer && builtins.elem "openid" p.scopes
      ) "oidc.providers.${n} requires HTTPS issuer and openid scope")
      (rule (
        p.sharedCallback == null
        || (
          lib.hasPrefix "https://" (cfg.virtualHosts.${p.sharedCallback.host}.publicOrigin or "")
          && builtins.match "(/[a-zA-Z0-9_-]+)+" p.sharedCallback.path != null
          && !(lib.hasPrefix "/_gate/" (p.sharedCallback.path + "/"))
          && builtins.all (
            other: other == n || cfg.oidc.providers.${other}.sharedCallback != p.sharedCallback
          ) (builtins.attrNames cfg.oidc.providers)
        )
      ) "oidc.providers.${n}.sharedCallback requires a unique path on a configured HTTPS virtual host")
      (rule (builtins.all (s: builtins.match "[!-~]+" s != null && !(lib.hasInfix "\"" s || lib.hasInfix "\\" s)) p.scopes)
        "oidc.providers.${n}.scopes must contain individual OAuth scope tokens")
      (rule (p.groupsClaim == "" || !(builtins.hasAttr p.groupsClaim p.claims))
        "oidc.providers.${n}.groupsClaim conflicts with an explicit claim")
    ] ++ mapRules (claimsPolicy.schema p) (name: field:
      let path = lib.showOption [ "oidc" "providers" n "claims" name ];
      in [
        (rule (claimsPolicy.literal name && name != "sub") "${path} requires a valid name other than reserved sub")
        (rule (builtins.all (scope: builtins.elem scope p.scopes) field.requiresScopes)
          "${path}.requiresScopes missing from scopes: ${lib.concatStringsSep ", " (lib.subtractLists p.scopes field.requiresScopes)}")
      ])
  )
  ++ mapRules cfg.accessPolicies (
    name: p:
    let
      path = lib.showOption [ "accessPolicies" name ];
      client = if p.oidc == null then null else cfg.oidc.providers.${p.oidc.provider} or null;
    in
    [
      (rule (!p.provider) "${path}.provider was removed. Use ${path}.oidc.provider instead.")
      (rule (!p.requireAnyGroup)
        "${path}.requireAnyGroup was removed. Use ${path}.oidc.allow.any or omit allow for an empty list.")
      (rule (name != "public") "${path} is reserved for anonymous access")
      (rule ((p.oidc != null) != (p.forwardAuth != null))
        "${path} requires exactly one of oidc and forwardAuth")
      (rule (p.oidc == null || client != null) "${path}.oidc.provider references an unknown client")
      (rule (p.forwardAuth == null || (
        lib.hasPrefix "/" p.forwardAuth.loginPath && !lib.hasPrefix "//" p.forwardAuth.loginPath
      )) "${path}.forwardAuth.loginPath requires a local path")
    ] ++ lib.optionals (client != null) (claimsPolicy.references rule "${path}.oidc.allow" client p.oidc.allow)
  );
  failures = map (r: r.message) (lib.filter (r: !r.assertion) checks);
  site =
    if failures != [ ] then
      throw (lib.concatStringsSep "\n" failures)
    else
      import ./render.nix {
        inherit lib pkgs routes claimsPolicy tailscaleCertDirectory;
        inherit (timeouts) seconds;
        cfg = cfg // { inherit listeners; };
        certs = acme;
      };
  package = pkgs.callPackage ./package.nix { inherit site gateCrane; };
  lowPorts = builtins.any (e: e.port < 1024) endpoints;
  groups = lib.unique (
    cfg.supplementaryGroups
    ++ lib.filter (g: g != null) (
      map (
        h:
        if h.tls.useACMEHost != null then
          (acme.${h.tls.useACMEHost}.group or null)
        else if h.tls.files != null then
          h.tls.files.readGroup
        else
          null
      ) hosts
    )
  );
in
{
  imports = [ (import ./tailscale-certs.nix tailscaleCertDirectory) ];
  options.services.gate = {
    enable = lib.mkEnableOption "Gate compiled reverse proxy";
    accessLog = opt types.bool true
      "Log one access record per request. Disable to reduce journal traffic on busy sites. Operational warnings and errors remain enabled.";
    supplementaryGroups = list "Extra groups for the Gate service, for example to reach an upstream Unix socket.";
    signedLinks = collection {
      secretFile = req privatePath "Absolute path outside the Nix store to a signing secret loaded by systemd.";
      format = opt (types.enum [
        "raw"
        "nginx-set"
      ]) "raw" "Read a raw secret or extract the secure link secret from an nginx set directive.";
    } "Named secrets for expiring download links. Select a key with the route's signedLink option.";
    transports = collection {
      type = opt (types.enum [ "device" "tailscale" "nebula" "yggdrasil" ]) "device"
        "Bind to explicit devices or use the kernel interface of an enabled NixOS network service. Gate leaves network management to that service.";
      network = optionalText "Override the Nebula network name. By default Gate looks up the transport name in services.nebula.networks. The network must be enabled with a fixed TUN device. Only valid for type nebula.";
      interfaces = list "Distinct Linux interfaces to bind. Required for type device. Other types derive their interface from NixOS.";
      addresses = list "IPv4 or IPv6 addresses to bind on each interface, without brackets. Required for device, optional for nebula (defaults to 0.0.0.0). Omit for tailscale (dual stack) and yggdrasil (IPv6).";
      requiredForReadiness = flag "Wait for every device and socket of listeners using this transport before notifying systemd. By default missing devices retry in the background.";
    } "Reusable network bindings for listeners. The names ip, tailscale, nebula and yggdrasil are reserved.";
    defaults.listener = timeouts.listener.defaults;
    defaults.upstream = timeouts.upstream.defaults;
    listeners = collection (timeouts.listener.options // {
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
    }) "Named sockets shared by virtual hosts. Overlapping addresses and ports require disjoint interfaces.";
    upstreams = collection (timeouts.upstream.options // {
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
    }) "Named backend pools referenced by proxyTo.";
    virtualHosts =
      collection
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
          tls.useACMEHost = optionalText "Name of a certificate in security.acme.certs. Choose one of tls.useACMEHost, tls.files or tls.tailscale for HTTPS.";
          tls.tailscale = flag "Fetch a certificate for this node’s MagicDNS name from tailscaled. Enable Tailscale HTTPS certificates first. Listener selection is independent.";
          tls.files = opt (types.nullOr (sub {
            fullchainFile = req types.str "PEM file containing the leaf certificate followed by its intermediate certificates.";
            keyFile = req privatePath "Absolute path outside the Nix store to the matching PEM private key.";
            readGroup = optionalText "Group that grants the Gate service read access to the certificate and private key.";
          })) null "Explicit certificate and key files for HTTPS when using an external certificate manager.";
          tls.trustBundleFile = text "PEM trust roots for validating this host's certificate at load time. Empty uses system roots.";
          routing.tablePrefixes = list "Compile these path subtrees as DFA tables instead of native Rust branches. / selects the whole host. /api covers /api and its descendants, never /apiary. No location declaration is required. If a host's native selector exceeds the size limit, the build fails and suggests this option.";
          locations = collection routes.location "Routes keyed by literal path. Gate tries exact matches, then patterns, then the longest matching segment prefix.";
          patterns =
            opt (types.listOf (sub routes.pattern)) [ ]
              "Regex routes tested in list order. The first eligible match wins. Each pattern supports the same actions as a location.";
        }
        "Sites keyed by lowercase canonical hostname. Each host selects listeners, an access policy and routes.";
    oidc.providers = collection {
      issuer = req types.str "HTTPS issuer URL used for discovery and ID token validation.";
      clientId = req types.str "Client identifier registered with the identity provider.";
      clientSecretFile = req privatePath "Absolute path outside the Nix store to the client secret. systemd loads the file as a service credential.";
      scopes = opt (types.listOf types.str) [
        "openid"
      ] "OAuth scope tokens requested at login. Include `openid`. Gate never infers scopes from claim names.";
      session = {
        maxAge = duration "7d"
          "Maximum session age since login. Refresh never extends this deadline. Use a positive duration such as 30m, 8h or 7d. Without refresh the ID token can expire sooner.";
        idleTimeout = duration "24h"
          "Expire a session after this much time without an authenticated request. WebSocket frames do not count as requests. Use a positive duration in s, m, h or d.";
        refresh = {
          enable = opt types.bool true
            "Refresh identity on demand when the provider issues a refresh token. Gate stores the token encrypted and requires a fresh signed ID token to renew access.";
          beforeExpiry = duration "2m"
            "Start refreshing on the first request within this interval of ID token expiry. Gate limits the interval to half the token lifetime. Use a positive duration in s, m, h or d.";
        };
      };
      groupsClaim = text "Name of the ID token string array used by bare group selectors. An empty string disables this shorthand. Do not declare the same key in `claims`.";
      claimsRequest = opt (types.enum [ "auto" "always" "never" ]) "auto"
        "Request declared fields via the voluntary OIDC claims parameter when advertised by discovery (auto), always or never. This controls the sign-in request only. Gate still reads eligible fields from their configured sources.";
      claims = collection {
        source = req (types.enum [ "idToken" "userInfo" ])
          "Read this field exclusively from the verified ID token or from UserInfo at login and renewal. Selecting UserInfo requires a discovered HTTPS endpoint returning JSON with the same subject.";
        type = req (types.enum [ "string" "stringList" ])
          "Require a JSON string for equality or an array of strings for membership. A missing or malformed field satisfies no test on that field.";
        requiresScopes = list "Nix checks that the client requests each listed scope. Gate also checks the original grant and current token response. An empty list adds no scope requirement.";
      } "Authorization fields keyed by literal top-level JSON names. The verified subject `sub` is built in. Declare only trusted values. Gate stores all eligible declared fields for this client, including fields unused by the current policy.";
      signingAlgorithm = opt (types.enum [
        "RS256"
        "ES256"
      ]) "RS256" "Accepted signing algorithm for ID tokens from this provider.";
      sharedCallback =
        opt
          (types.nullOr (sub {
            host = req types.str "Configured HTTPS virtual host that receives the shared callback.";
            path = req types.str "Unique callback path on that host, outside the reserved `/_gate/` prefix.";
          }))
          null
          "Register one callback for several hosts. By default each host receives its own callback at `/_gate/oidc/callback`.";
    } "Named OpenID Connect clients. A protected host uses one provider across its native policies.";
    accessPolicies =
      collection
        {
          provider = mkOption { type = removedOption; visible = false; description = "Removed. Use oidc.provider."; };
          requireAnyGroup = mkOption { type = removedOption; visible = false; description = "Removed. Use oidc.allow.any."; };
          oidc = opt (types.nullOr (sub {
            provider = req types.nonEmptyStr "Name of the client configured in `oidc.providers`.";
            allow = claimsPolicy.option;
          })) null "Authenticate with Gate's native OpenID Connect client. Choose exactly one of oidc and forwardAuth.";
          forwardAuth =
            opt
              (types.nullOr (sub {
                checkUrl = req types.nonEmptyStr "Absolute URL of the authentication check endpoint, including its path.";
                unixSocket = optionalText "Optional Unix socket for reaching the authentication service instead of TCP.";
                loginPath =
                  opt types.str "/oauth2/start"
                    "Local sign-in path for eligible requests when the external check returns 401.";
              }))
              null
              "Delegate authentication to an external HTTP service. A successful 2xx check admits the request.";
          passIdentity = flag "Send X-Gate-Issuer and X-Gate-Subject to the upstream. With forwardAuth these identify the policy and the returned user.";
        }
        "Named rules referenced by host or route access. The name `public` is reserved for anonymous access.";
  };
  config = mkIf cfg.enable {
    assertions = checks;
    system.build.gate = package;
    system.build.gateSource = site;
    users.users.gate = {
      isSystemUser = true;
      group = "gate";
    };
    users.groups.gate = { };
    networking.firewall = firewallPorts (builtins.filter (l: l.interfaces == [ ]) opened) // {
      interfaces = lib.genAttrs (lib.unique (lib.concatMap (l: l.interfaces) opened)) (
        dev: firewallPorts (builtins.filter (l: builtins.elem dev l.interfaces) opened)
      );
    };
    systemd.services.gate = {
      wantedBy = [ "multi-user.target" ];
      after = [ "network.target" ];
      environment.SSL_CERT_FILE = config.security.pki.caBundle;
      serviceConfig = {
        Type = "notify";
        TimeoutStartSec = 35;
        User = "gate";
        Group = "gate";
        SupplementaryGroups = groups;
        ExecStart = "${package}/bin/gate serve";
        ExecReload = "${package}/bin/gate reload-certificates";
        Restart = "on-failure";
        RestartSec = 3;
        TimeoutStopSec = 45;
        RuntimeDirectory = "gate";
        RuntimeDirectoryMode = "0700";
        UMask = "0077";
        StateDirectory = lib.optional (cfg.accessPolicies != { }) "gate";
        StateDirectoryMode = "0700";
        LoadCredential =
          lib.mapAttrsToList (n: p: "oidc-${n}:${p.clientSecretFile}") cfg.oidc.providers
          ++ lib.mapAttrsToList (n: v: "signed-${n}:${v.secretFile}") cfg.signedLinks;
        NoNewPrivileges = true;
        ProtectSystem = "strict";
        ProtectHome = true;
        PrivateTmp = true;
        CapabilityBoundingSet = lib.optional lowPorts "CAP_NET_BIND_SERVICE";
        AmbientCapabilities = lib.optional lowPorts "CAP_NET_BIND_SERVICE";
      };
    };
  };
}
