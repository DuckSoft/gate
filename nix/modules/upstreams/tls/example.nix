{
  services.gate.upstreams.dashboard = {
    protocol = "https";
    endpoints = [ { address = "192.0.2.10"; port = 8443; } ];
    tls.serverName = "dashboard.internal.example.net";
    hostHeader = "dashboard.internal.example.net";
  };
}
