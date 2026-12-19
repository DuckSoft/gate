{
  systemd.sockets.reports = {
    listenStreams = [ "/run/reports.sock" ];
    socketConfig = {
      SocketGroup = "gate";
      SocketMode = "0660";
    };
  };

  services.gate.upstreams = {
    dashboard.endpoints = [ { address = "127.0.0.1"; port = 3000; } ];
    search.endpoints = [ { unix = "/run/search/http.sock"; } ];
    reports = {
      endpoints = [ { systemdSocket = "reports"; } ];
      ioTimeout = "30s";
    };
  };

  services.gate.virtualHosts.localhost.locations."/reports".proxyTo = "reports";
}
