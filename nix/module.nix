{
  config,
  lib,
  pkgs,
  gateCrane,
  ...
}:
let
  cfg = config.services.gate;
  gateLib = import ./lib.nix { inherit lib; };
  inherit (gateLib) opt list rule removedOption;
  inherit (lib) types mkIf;

  claimsPolicy = import ./claims.nix { inherit lib; };
  timeouts = import ./timeouts.nix { inherit lib cfg rule removedOption; };
  acme = config.security.acme.certs;
  # Resolve both forms once, independently of the final ACME attrset.
  virtualHosts = lib.mapAttrs (name: h:
    if h.tls.enableACME then h // { tls = h.tls // { useACMEHost = name; }; } else h
  ) cfg.virtualHosts;
  subscribers = builtins.groupBy (h: h.tls.useACMEHost)
    (lib.filter (h: h.tls.useACMEHost != null) hosts);
  tailscaleCertDirectory = name: "/var/lib/gate-tailscale/${name}";
  allowedPolicy = p: p == "public" || builtins.hasAttr p cfg.accessPolicies;
  metrics = import ./metrics.nix { inherit lib cfg listeners gateLib; };
  routes = import ./routes.nix {
    inherit lib cfg rule allowedPolicy metrics;
    inherit (gateLib) opt req sub flag text list optionalText;
  };

  # Keep the option declaration site in NixOS metadata. Only checks and
  # derived values may depend on the merged configuration.
  component = path: args:
    let
      part = import path ({ inherit lib cfg gateLib; } // args);
    in
    part // {
      module = {
        _file = toString path;
        options.services.gate = part.options;
      };
    };
  transports = component ./modules/transports/default.nix { inherit config; };
  inherit (transports) listeners;
  ingress = component ./modules/listeners/default.nix { inherit listeners timeouts; };
  backends = component ./modules/upstreams/default.nix { inherit config timeouts groups; };
  components = [
    transports
    ingress
    (component ./modules/virtual-hosts/default.nix {
      inherit acme routes allowedPolicy;
      ts = config.services.tailscale;
    })
    backends
    (component ./modules/signed-links/default.nix { })
    (component ./modules/oidc/default.nix { inherit claimsPolicy timeouts; })
    (component ./modules/access-policies/default.nix { inherit claimsPolicy; })
  ];

  # Direct gateSource builds must reject the same sites as NixOS activation.
  checks = [
    (rule (
      cfg.listeners != { } && cfg.virtualHosts != { }
    ) "enable requires listeners and virtualHosts")
  ] ++ lib.concatMap (part: part.checks) components;
  failures = map (r: r.message) (lib.filter (r: !r.assertion) checks);
  site =
    if failures != [ ] then
      throw (lib.concatStringsSep "\n" failures)
    else
      import ./render.nix {
        inherit lib pkgs routes claimsPolicy tailscaleCertDirectory;
        inherit (timeouts) seconds;
        cfg = cfg // { inherit listeners virtualHosts; inherit (backends) upstreams; };
        certs = acme;
      };
  package = pkgs.callPackage ./package.nix { inherit site gateCrane; };
  inherit (ingress) lowPorts;
  hosts = builtins.attrValues virtualHosts;
  poolNames = builtins.attrNames cfg.upstreams;
  poolIndexMap = builtins.listToAttrs (lib.imap0 (i: n: lib.nameValuePair n i) poolNames);
  credIndexMap = lib.mapAttrs (_: u:
    builtins.listToAttrs (lib.imap0 (i: n: lib.nameValuePair n i) (builtins.attrNames u.credentials))
  ) cfg.upstreams;
  referencedUpstreamCredentials =
    let
      allRefs = lib.concatMap (h:
        lib.concatMap routes.routeCredentials (builtins.attrValues h.locations ++ h.patterns)
      ) hosts;
      validRefs = lib.filter (ref:
        builtins.hasAttr ref.pool cfg.upstreams
        && builtins.hasAttr ref.name cfg.upstreams.${ref.pool}.credentials
      ) allRefs;
      entries = map (ref:
        let
          pIdx = poolIndexMap.${ref.pool};
          cIdx = credIndexMap.${ref.pool}.${ref.name};
          file = cfg.upstreams.${ref.pool}.credentials.${ref.name}.file;
        in
        "upcred-${toString pIdx}-${toString cIdx}:${file}"
      ) validRefs;
    in
    lib.sort builtins.lessThan (lib.unique entries);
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
  imports = map (part: part.module) components ++ [
    (import ./tailscale-certs.nix tailscaleCertDirectory)
  ];

  # Extend the merged list. Defining a cert just to add a reload hook would
  # silently create missing references and shadow defaults.reloadServices.
  options.security.acme.certs = lib.mkOption {
    type = types.attrsOf (types.submodule ({ name, ... }: {
      options.reloadServices = lib.mkOption {
        apply = services:
          if cfg.enable && subscribers ? ${name} then
            lib.unique (services ++ [ "gate.service" ])
          else services;
      };
    }));
  };

  options.services.gate = {
    enable = lib.mkEnableOption "Gate compiled reverse proxy";
    defaults.metrics = metrics.defaults;
    accessLog = opt types.bool true
      "Log one access record per request. Disable to reduce journal traffic on busy sites. Operational warnings and errors remain enabled.";
    supplementaryGroups = list "Extra groups for the Gate service, for example to reach an upstream Unix socket.";
  };
  config = mkIf cfg.enable {
    assertions = checks;
    security.acme.certs =
      let defaults = config.security.acme.defaults;
      in lib.mapAttrs (name: h: { config, ... }: {
        extraDomainNames = h.serverAliases;
        webroot = mkIf (config.dnsProvider == null
          && !(config.inheritDefaults && defaults.webroot != null))
          (lib.mkDefault "/var/lib/acme/acme-challenge/${name}");
      }) (lib.filterAttrs (_: h: h.tls.enableACME) cfg.virtualHosts);
    system.build.gate = package;
    system.build.gateSource = site;
    users.users.gate = {
      isSystemUser = true;
      group = "gate";
    };
    users.groups.gate = { };
    networking.firewall = ingress.firewall;
    systemd.services.gate = {
      wantedBy = [ "multi-user.target" ];
      # Let systemd start the application on traffic. A failed socket must not
      # prevent Gate from serving other sites.
      after = [ "network.target" ] ++ backends.socketUnits;
      wants = backends.socketUnits;
      # HTTP-01 needs the listener before lego starts validation.
      before = lib.mapAttrsToList (name: _: "acme-order-renew-${name}.service")
        (lib.filterAttrs (name: h: h.tls.enableACME && acme.${name}.webroot != null) cfg.virtualHosts);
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
          ++ lib.mapAttrsToList (n: v: "signed-${n}:${v.secretFile}") cfg.signedLinks
          ++ referencedUpstreamCredentials;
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
