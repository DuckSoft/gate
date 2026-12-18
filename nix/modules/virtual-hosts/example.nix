{
  services.gate.virtualHosts.localhost = {
    listeners = [ "local" ];
    publicOrigin = "http://localhost:8080";
    access = "public";
    locations."/".proxyTo = "dashboard";
  };
}
