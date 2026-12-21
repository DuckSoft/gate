{
  services.gate.upstreams.dashboard = {
    endpoints = [
      { address = "127.0.0.1"; port = 3000; }
      { address = "127.0.0.1"; port = 3001; }
    ];
    ioTimeout = "2m";
    credentials.apiToken.file = "/run/secrets/dashboard-api-token";
  };
}
