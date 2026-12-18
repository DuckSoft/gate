{
  services.gate.upstreams = {
    dashboard.endpoints = [ { address = "127.0.0.1"; port = 3000; } ];
    reports.endpoints = [ { unix = "/run/reports/http.sock"; } ];
  };
}
