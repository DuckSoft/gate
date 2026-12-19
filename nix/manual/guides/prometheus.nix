{ ... }:
{
  services.gate = {
    listeners.monitoring = {
      addresses = [ "127.0.0.1" ];
      port = 9191;
      protocol = "http";
    };

    virtualHosts."127.0.0.1" = {
      publicOrigin = "http://127.0.0.1:9191";
      listeners = [ "monitoring" ];
      access = "public";
      locations."/metrics".metrics = { };
    };
  };

  services.prometheus = {
    enable = true;
    listenAddress = "127.0.0.1";
    port = 9090;
    scrapeConfigs = [
      {
        job_name = "gate";
        scrape_interval = "15s";
        static_configs = [ { targets = [ "127.0.0.1:9191" ]; } ];
      }
    ];
  };
}
