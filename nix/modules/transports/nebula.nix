{
  services.gate.transports = {
    lab.type = "nebula";
    work = { type = "nebula"; network = "office"; };
  };
  services.gate.listeners.labWeb = {
    transport = "lab";
    protocol = "http";
    port = 8080;
  };
}
