{
  services.gate.virtualHosts.localhost.locations = {
    "/metrics".metrics = { };
    "/metrics/work".metrics.include = [ "activity" "upstreams" ];
    "/healthz" = { match = "exact"; returnStatus = 204; };
    "/api" = { proxyTo = "dashboard"; stripPrefix = true; };
  };
}
