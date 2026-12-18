{
  services.gate.virtualHosts.localhost.locations = {
    "/docs" = { proxyTo = "dashboard"; };
    "/ready" = { match = "exact"; returnStatus = 204; };
    "/legacy" = { redirect.target = "/docs"; };
    "/manual" = { file = { root = "/srv/docs"; relative = "index.html"; }; };
  };
}
