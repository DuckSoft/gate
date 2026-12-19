# A metrics view projects measurements from the whole compiled site.
{ lib, cfg, listeners, gateLib }:
let
  inherit (lib) types;
  inherit (gateLib) opt flag rule;
  scoped = [ "requests" "latency" "certificates" ];
  families = scoped ++ [ "activity" "upstreams" "authentication" "devices" "http3" ];
  granularity = types.enum [ "global" "listener" "host" "route" ];
  selection = t: types.nullOr (types.addCheck (types.listOf t)
    (xs: xs != [ ] && lib.unique xs == xs));
  fields = local: base:
    let
      field = path: type: fallback: description:
        opt type (if local then lib.attrByPath path fallback base else fallback) description // lib.optionalAttrs local {
          defaultText = lib.literalExpression ("services.gate.defaults.metrics." + lib.concatStringsSep "." path);
        };
    in {
      include = field [ "include" ] (selection (types.enum families)) null
        "Metric families to expose. Null selects all applicable families. A host filter permits only requests, latency and certificates.";
      virtualHosts = field [ "virtualHosts" ] (selection types.nonEmptyStr) null
        "Canonical host names to include before aggregation. Null includes all hosts and permits process-wide metrics.";
      granularity.requests = field [ "granularity" "requests" ] granularity "route"
        "Group completed requests by global, listener, host or route, retaining the status class.";
      granularity.latency = field [ "granularity" "latency" ] granularity "host"
        "Group request duration histograms by global, listener, host or route.";
    };
  loopback = name: builtins.all (a: lib.hasPrefix "127." a || a == "0:0:0:0:0:0:0:1")
    (listeners.${name}.normalized or [ ]);
  selected = m: lib.defaultTo (if m.virtualHosts == null then families else scoped) m.include;
in {
  defaults = fields false { };
  option = opt (types.nullOr (types.submodule ({ config, ... }: {
    options = fields true (if config.inheritDefaults then cfg.defaults.metrics else { }) // {
      inheritDefaults = opt types.bool true "Inherit defaults.metrics. Set false to start with Gate's built-in defaults.";
      allowAnonymousRemote = flag "Explicitly allow public metrics on non-loopback listeners. A view can expose other hosts. This permission is local to this location.";
    };
  }))) null "Serve a Prometheus text view on this exact path. An empty set enables the default view. Omit to disable.";
  checks = host: path: r:
    let m = r.metrics; in lib.optionals (m != null) [
      (rule (r.match == "exact") "${path}.metrics requires exact matching")
      (rule (m.allowAnonymousRemote || lib.defaultTo host.access r.access != "public"
        || builtins.all loopback host.listeners)
        "${path}.metrics requires loopback, an access policy or explicit allowAnonymousRemote")
      (rule (m.virtualHosts == null || builtins.all (n: builtins.hasAttr n cfg.virtualHosts) m.virtualHosts)
        "${path}.metrics references an unknown virtual host")
      (rule (m.virtualHosts == null || builtins.all (k: builtins.elem k scoped) (selected m))
        "${path}.metrics host filters permit only requests, latency and certificates")
      (rule (!r.websocket && builtins.all (k: !(builtins.elem (lib.toLower k)
        [ "content-type" "content-length" "cache-control" ])) (builtins.attrNames r.responseHeaders))
        "${path}.metrics cannot upgrade or override response framing, media type or caching")
    ];
  render = hostIds: m:
    let
      inherit (import ./rust.nix { inherit lib; }) array struct;
      enabled = k: builtins.elem k (selected m);
      level = k: "Level::" + (if enabled k then lib.toUpper (builtins.substring 0 1 m.granularity.${k})
        + builtins.substring 1 (-1) m.granularity.${k} else "Off");
    in "Action::Metrics(" + struct "View" ({
      hosts = array (map (n: hostIds.${n}) (lib.defaultTo [ ] m.virtualHosts));
      requests = level "requests";
      latency = level "latency";
    } // lib.genAttrs [ "certificates" "activity" "upstreams" "authentication" "devices" "http3" ]
      (k: lib.boolToString (enabled k))) + ")";
}
