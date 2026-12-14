# Replace the hostname, ACME contact and backend port. Put the Cloudflare
# token in /run/secrets/cloudflare-dns on the host before switching.
{ ... }:
{
  security.acme = {
    acceptTerms = true;
    defaults.email = "ops@example.net";
    certs."app.example.net" = {
      dnsProvider = "cloudflare";
      credentialFiles.CF_DNS_API_TOKEN_FILE = "/run/secrets/cloudflare-dns";
      reloadServices = [ "gate.service" ];
    };
  };

  services.gate = {
    enable = true;

    listeners = {
      http = {
        addresses = [ "0.0.0.0" "::" ];
        port = 80;
        protocol = "http";
        openFirewall = true;
      };
      https = {
        addresses = [ "0.0.0.0" "::" ];
        port = 443;
        protocol = "https";
        openFirewall = true;
      };
    };

    upstreams.dashboard.endpoints = [
      { address = "127.0.0.1"; port = 3000; }
    ];

    virtualHosts."app.example.net" = {
      publicOrigin = "https://app.example.net";
      listeners = [ "http" "https" ];
      forceSSL = true;
      tls.useACMEHost = "app.example.net";
      access = "public";

      locations."/" = {
        proxyTo = "dashboard";
        websocket = true;
      };
      locations."/healthz" = {
        match = "exact";
        returnStatus = 204;
      };
    };
  };
}
