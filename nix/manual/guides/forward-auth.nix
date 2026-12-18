# Imports alongside the HTTPS example: reuses the http and https listeners
# and a separate backend for the protected application.
{ ... }:
{
  security.acme.certs."sso.example.net" = {
    dnsProvider = "cloudflare";
    credentialFiles.CF_DNS_API_TOKEN_FILE = "/run/secrets/cloudflare-dns";
    reloadServices = [ "gate.service" ];
  };

  services.gate = {
    upstreams.privateDashboard.endpoints = [
      { address = "127.0.0.1"; port = 3002; }
    ];

    upstreams.oauth2-proxy.endpoints = [
      { unix = "/run/oauth2-proxy/http.sock"; }
    ];

    accessPolicies.sso = {
      passIdentity = true;
      forwardAuth = {
        checkUrl = "http://oauth2-proxy.internal/oauth2/auth";
        unixSocket = "/run/oauth2-proxy/http.sock";
        loginPath = "/oauth2/start";
      };
    };

    virtualHosts."sso.example.net" = {
      publicOrigin = "https://sso.example.net";
      listeners = [ "http" "https" ];
      forceSSL = true;
      tls.useACMEHost = "sso.example.net";
      access = "sso";

      locations = {
        # Expose the auth service's own login and callback endpoints publicly.
        "/oauth2" = {
          access = "public";
          proxyTo = "oauth2-proxy";
        };
        "/" = {
          proxyTo = "privateDashboard";
          websocket = true;
        };
        "/api" = {
          proxyTo = "privateDashboard";
          unauthenticated = "status401";
        };
        "/healthz" = {
          match = "exact";
          access = "public";
          returnStatus = 204;
        };
      };
    };
  };
}
