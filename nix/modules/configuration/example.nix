{
  services.gate = {
    enable = true;
    listeners.local = {
      addresses = [ "127.0.0.1" ];
      port = 8080;
      protocol = "http";
    };
    virtualHosts.localhost = {
      listeners = [ "local" ];
      publicOrigin = "http://localhost:8080";
      access = "public";
      locations = {
        "/" = { proxyTo = "dashboard"; };
        "/healthz" = { match = "exact"; returnStatus = 204; };
      };
    };
    upstreams.dashboard.endpoints = [
      { address = "127.0.0.1"; port = 3000; }
    ];
  };
}
