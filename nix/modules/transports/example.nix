{
  services.gate.transports.private = {
    type = "device";
    interfaces = [ "wg0" ];
    addresses = [ "0.0.0.0" ];
  };
  services.gate.listeners.internal = {
    transport = "private";
    protocol = "http";
    port = 8080;
    openFirewall = true;
  };
}
