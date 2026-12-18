# Imports alongside the HTTPS example: reuses the http and https listeners
# and adds a second host with multi-path routing and signed downloads.
{ ... }:
{
  security.acme.certs."files.example.net" = {
    dnsProvider = "cloudflare";
    credentialFiles.CF_DNS_API_TOKEN_FILE = "/run/secrets/cloudflare-dns";
    reloadServices = [ "gate.service" ];
  };

  services.gate = {
    upstreams = {
      frontend.endpoints = [ { address = "127.0.0.1"; port = 3001; } ];
      api.endpoints = [ { unix = "/run/myapp/api.sock"; } ];
    };

    signedLinks.downloads = {
      secretFile = "/run/secrets/downloads-key";
      format = "raw";
    };

    virtualHosts."files.example.net" = {
      publicOrigin = "https://files.example.net";
      listeners = [ "http" "https" ];
      forceSSL = true;
      tls.useACMEHost = "files.example.net";
      access = "public";

      locations = {
        "/healthz" = {
          match = "exact";
          returnStatus = 204;
        };

        # Strip /api before forwarding over a Unix socket.
        # /api/users -> /users; /apiv2 does NOT match (segment boundary).
        "/api" = {
          proxyTo = "api";
          stripPrefix = true;
          excludePrefix = [ "/api/internal/" ];
        };

        # Block excluded internal paths explicitly.
        "/api/internal" = {
          returnStatus = 404;
        };

        # Fallback for everything else.
        "/" = {
          proxyTo = "frontend";
        };
      };

      # Ordered regex patterns run after exact locations and before prefixes.
      patterns = [
        {
          regex = "^/docs/v([0-9]+)/(.*)$";
          redirect = {
            status = 301;
            target = "/archive/$1/$2";
          };
        }
        {
          regex = "^/downloads/([a-zA-Z0-9._-]+)$";
          signedLink = "downloads";
          file = {
            root = "/srv/downloads";
            relative = "$1";
            downloadNameParameter = "filename";
          };
        }
      ];
    };
  };
}
