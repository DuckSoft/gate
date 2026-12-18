{
  services.gate.virtualHosts."app.example.net".tls.useACMEHost = "app.example.net";
  security.acme.certs."app.example.net".reloadServices = [ "gate.service" ];
}
