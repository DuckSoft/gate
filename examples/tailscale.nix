# Replace this with the machine's full MagicDNS name. Join the tailnet
# and enable HTTPS certificates in Tailscale before using this site.
{ config, ... }:
let
  host = "web.example-tailnet.ts.net";
in
{
  services.tailscale.enable = true;
  services.prometheus = {
    enable = true;
    listenAddress = "127.0.0.1";
  };

  services.gate = {
    enable = true;
    listeners.tailnet = {
      transport = "tailscale";
      protocol = "https";
      port = 443;
      openFirewall = true;
    };

    upstreams.metrics.endpoints = [
      {
        address = "127.0.0.1";
        port = config.services.prometheus.port;
      }
    ];

    virtualHosts.${host} = {
      publicOrigin = "https://${host}";
      listeners = [ "tailnet" ];
      tls.tailscale = true;
      # Everyone who can reach this listener can read the dashboard.
      access = "public";
      locations."/".proxyTo = "metrics";
    };
  };
}
