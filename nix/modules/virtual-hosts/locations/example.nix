{
  services.gate.virtualHosts.localhost.locations = {
    "/healthz" = { match = "exact"; returnStatus = 204; };
    "/api" = { proxyTo = "dashboard"; stripPrefix = true; };
  };
}
