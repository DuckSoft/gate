{
  lib, cfg, opt, req, sub, flag, text, list, optionalText, rule, allowedPolicy, metrics,
}:
let
  inherit (lib) types;
  access = host: route: if route.access == null then host.access else route.access;
  # Literal locations and ordered regex patterns share the same actions and policy overrides.
  common = {
    access = optionalText "Access policy for this route. Null inherits the host policy. Use `public` to allow anonymous requests.";
    proxyTo = optionalText "Name of the upstream pool to receive matching requests. Choose exactly one of proxyTo, returnStatus, redirect or file.";
    returnStatus = opt (types.nullOr (
      types.addCheck types.int (s: s == 204 || (s >= 400 && s <= 599))
    )) null "Send an empty response with status 204 or a status from 400 through 599.";
    unauthenticated =
      opt
        (types.enum [
          "redirect"
          "status401"
        ])
        "redirect"
        "Start login for eligible browser requests or always return 401 when the session is missing.";
    websocket = flag "Allow HTTP/1.1 WebSocket upgrades on this route.";
    stripPrefix = flag "Remove the matched literal prefix before proxying. The upstream path always starts with a slash.";
    rewritePath = optionalText "Replace the upstream path. Cannot be combined with stripPrefix. Use `{path}` or a regex capture such as `$1`. Omit the query and fragment. Gate preserves the original query verbatim.";
    redirect = opt (types.nullOr (sub {
      status = opt (types.enum [
        301
        302
        303
        307
        308
      ]) 302 "HTTP status for this redirect. Use 307 or 308 to preserve the request method.";
      target = req types.nonEmptyStr "Local path or absolute HTTP(S) URL with a fixed origin. Use `{path}` and regex captures only in the path. Omit the query and fragment. Gate preserves the original query verbatim.";
    })) null "Redirect the client to another URL and preserve the request query string.";
    file = opt (types.nullOr (sub {
      root = req types.nonEmptyStr "Directory containing the files. The Gate service must be able to read it.";
      relative = req types.str "Path below the root. Use `{path}` or regex captures such as `$1` to select a file.";
      downloadNameParameter = text "Query parameter supplying an attachment filename. Leave empty to serve the file inline.";
    })) null "Serve a file below a fixed directory for GET and HEAD requests.";
    signedLink = optionalText "Name of the signing key used to verify the `md5` and `expires` query parameters.";
    clientNetworks = list "Allowed client IP networks in CIDR notation. An empty list allows any peer address.";
    excludePrefix = list "Skip this route when the path starts with any listed string and continue matching other routes.";
    requestHeaders =
      opt (types.attrsOf types.str) { }
        "Headers to set on the upstream request. An empty value removes the header.";
    responseHeaders =
      opt (types.attrsOf types.str) { }
        "Headers to set on proxied responses, local status replies and file responses.";
    rejectCrossSite = flag "Reject requests marked `cross-site` by the Sec-Fetch-Site header.";
    originPolicy =
      opt
        (types.enum [
          "default"
          "same-origin"
          "same-origin-or-absent"
        ])
        "default"
        "Check Origin against the public origin. The default checks native OIDC WebSockets and methods other than GET, HEAD and OPTIONS. The explicit modes check every request and differ on missing Origin.";
    maxBodyBytes =
      opt types.ints.unsigned 0
        "Maximum request body size in bytes. Zero disables the route limit.";
    strictCookies = flag "Set Secure, HttpOnly and SameSite=Strict on cookies returned by the upstream.";
    passAuthorization = flag "Preserve the client's Authorization header on a protected route when the backend also authenticates requests.";
    dropRequestHeaders = list "Header names to remove before applying upstreamOrigin and requestHeaders.";
    upstreamOrigin = optionalText "Replace an existing Origin header when forwarding to the backend. Empty leaves it unchanged.";
  };
  validTarget =
    s:
    builtins.match "[^[:space:][:cntrl:]?#]*" s != null
    && !(lib.hasInfix "\\" s);
  pathTemplate =
    s:
    (lib.hasPrefix "/" s && !(lib.hasPrefix "//" s))
    || lib.hasPrefix "{path}" s
    || lib.hasPrefix "$" s;
  # {path} includes its leading slash and can directly follow the origin.
  redirectOrigin =
    s:
    let
      parts = builtins.match "(https?://[^/@%{}$]+)(/.*|[{]path[}].*)?" s;
    in
    if parts == null then "" else builtins.head parts;
  validRedirect = s: validTarget s && (pathTemplate s || redirectOrigin s != "");
  validPath =
    p:
      lib.hasPrefix "/" p
      && !(lib.hasInfix "?" p)
      && !(lib.hasInfix "%" p)
      && !(lib.hasInfix "//" p)
      && !(lib.hasInfix "\\" p)
      && !(builtins.any (
        s:
        builtins.elem s [
          "."
          ".."
          "_gate"
        ]
      ) (lib.splitString "/" p));
  check = host: path: pattern: r:
    [
      (rule (
        (builtins.length (
          lib.filter (v: v != null) [
            r.proxyTo
            r.returnStatus
            r.redirect
            r.file
            (r.metrics or null)
          ]
        )) == 1
        && (r.proxyTo == null || builtins.hasAttr r.proxyTo cfg.upstreams)
      ) "${path} route needs one valid action")
      (rule (!pattern || !r.stripPrefix)
        "${path} stripPrefix requires a literal location")
      (rule (r.proxyTo != null || (!r.stripPrefix && r.rewritePath == null))
        "${path} stripPrefix and rewritePath require proxyTo")
      (rule (!r.stripPrefix || r.rewritePath == null)
        "${path} remove stripPrefix when using rewritePath")
      (rule (
        r.rewritePath == null
        || (validTarget r.rewritePath && pathTemplate r.rewritePath)
      ) "${path} rewritePath requires a proxy path without query, fragment, whitespace or backslash")
      (rule (
        r.redirect == null || validRedirect r.redirect.target
      ) "${path} redirect.target requires a local path or fixed HTTP(S) origin without query or fragment")
      (rule (builtins.all (
        k:
        builtins.match "[a-zA-Z0-9-]+" k != null
        && !(builtins.elem (lib.toLower k) [
          "host"
          "content-length"
          "transfer-encoding"
          "connection"
          "upgrade"
          "trailer"
        ])
      ) r.dropRequestHeaders) "${path} invalid request header removal")
      (rule (
        allowedPolicy (access host r) && (r.signedLink == null || builtins.hasAttr r.signedLink cfg.signedLinks)
      ) "${path} unknown access policy or signed-link secret")
    ];
in
{
  inherit access validPath redirectOrigin;
  renderMetrics = metrics.render;
  location = { config, ... }: { options = common // {
    metrics = metrics.option;
    match =
      (opt
        (types.enum [
          "prefix"
          "exact"
        ])
        (if config.metrics != null then "exact" else "prefix")
        "Match a literal location exactly or as a path segment prefix.") // {
          defaultText = lib.literalExpression ''"exact" for metrics, "prefix" otherwise'';
        };
  }; };
  pattern = common // {
    regex = req types.str "Rust regular expression matched against the normalized path. Anchor it with ^ to match from the start.";
  };
  checks = name: host:
    let
      base = lib.showOption [ "virtualHosts" name ];
    in
    lib.concatLists (lib.mapAttrsToList (key: r:
      let path = "${base}.locations.${lib.showOption [ key ]}";
      in [ (rule (validPath key) "${path} invalid path") ] ++ check host path false r ++ metrics.checks host path r
    ) host.locations)
    ++ lib.concatLists (lib.imap0 (i: r:
      check host "${base}.patterns[${toString i}]" true r
    ) host.patterns);
}
