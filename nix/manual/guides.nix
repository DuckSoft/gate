[
  {
    slug = "first-site";
    title = "Your first local site";
    summary = "Coming from NixOS nginx or caddy, and running a minimal Gate site on localhost with no backend or firewall changes.";
    description = builtins.readFile ./guides/first-site.md;
    examples.main = { file = ../../examples/localhost.nix; fixture = "complete"; };
  }
  {
    slug = "static-site";
    title = "Serve a Nix-built site";
    summary = "Mount a directory and check redirects, compressed responses and ETags with curl.";
    description = builtins.readFile ./guides/static-site.md;
    examples.main = { file = ./guides/static-site.nix; fixture = "localSite"; };
  }
  {
    slug = "socket-activation";
    title = "Start a backend on demand";
    summary = "Connect to a systemd socket and watch an idle reports service wake up on the first request.";
    description = builtins.readFile ./guides/socket-activation.md;
    examples.main = { file = ./guides/socket-activation.nix; fixture = "localSite"; };
  }
  {
    slug = "prometheus";
    title = "Scrape Gate with Prometheus";
    summary = "Add a loopback metrics view, verify the scrape job and count application requests.";
    description = builtins.readFile ./guides/prometheus.md;
    examples.main = { file = ./guides/prometheus.nix; fixture = "localSite"; };
  }
  {
    slug = "https-reverse-proxy";
    title = "Public HTTPS reverse proxy";
    summary = "Expose a local web application over HTTPS with ACME certificates, HTTP-to-HTTPS redirects, WebSockets, and firewall rules.";
    description = builtins.readFile ./guides/https-reverse-proxy.md;
    examples.main = { file = ../../examples/https.nix; fixture = "complete"; };
  }
  {
    slug = "routing-and-downloads";
    title = "Routing, rewrites, and signed downloads";
    summary = "Combine exact locations, segment prefixes, regex capture patterns, exclusions, static files, and Nginx-compatible signed links on one host.";
    description = builtins.readFile ./guides/routing-and-downloads.md;
    examples.main = { file = ./guides/routing-and-downloads.nix; fixture = "httpsExample"; };
  }
  {
    slug = "tailscale-internal";
    title = "Private services on Tailscale";
    summary = "Bind a Gate listener strictly to a Tailscale interface with automatic Tailscale HTTPS certificates, keeping internal services off the public internet.";
    description = builtins.readFile ./guides/tailscale-internal.md;
    examples.main = { file = ../../examples/tailscale.nix; fixture = "complete"; };
  }
  {
    slug = "dashboard";
    title = "Protect a dashboard with OIDC";
    summary = "Use a team membership returned by your identity provider to restrict access to a dashboard.";
    description = builtins.readFile ./guides/dashboard.md;
    examples = {
      claims = { file = ../../examples/claims.nix; fixture = "audit"; };
      access = { file = ./guides/dashboard-access.nix; fixture = "httpsWithClaims"; };
    };
  }
  {
    slug = "multi-role-iap";
    title = "Multi-role OIDC, APIs, and shared callbacks";
    summary = "Protect a production-style app with compound OIDC group rules, identity headers, API 401 behavior, public health checks, HTTP/3, and shared callbacks.";
    description = builtins.readFile ./guides/multi-role-iap.md;
    examples = {
      main = { file = ../../example-proxy.nix; fixture = "complete"; };
      callback = { file = ./guides/shared-callback.nix; fixture = "multiRoleCallback"; };
    };
  }
  {
    slug = "forward-auth";
    title = "Delegate sign-in with forwardAuth";
    summary = "Use an external authentication service such as OAuth2 Proxy or Authelia over a Unix socket to protect routes in Gate.";
    description = builtins.readFile ./guides/forward-auth.md;
    examples.main = { file = ./guides/forward-auth.nix; fixture = "httpsExample"; };
  }
]
