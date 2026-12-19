{
  services.gate.virtualHosts.localhost.locations = {
    "/metrics".metrics = { };
    "/healthz" = { match = "exact"; returnStatus = 204; };
    "/api" = { proxyTo = "dashboard"; stripPrefix = true; };
  };
}
