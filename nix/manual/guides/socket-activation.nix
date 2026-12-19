{ pkgs, ... }:
let
  reports = pkgs.writeText "reports.py" ''
    import os
    import select
    import socket
    from http.server import BaseHTTPRequestHandler
    from socketserver import UnixStreamServer

    class Report(BaseHTTPRequestHandler):
        def do_GET(self):
            body = (os.environ["INVOCATION_ID"] + "\n").encode()
            self.send_response(200)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):
            pass  # A Unix socket peer has no IP address to log.

    with UnixStreamServer("", Report, bind_and_activate=False) as server:
        server.socket.close()
        server.socket = socket.socket(fileno=3)
        while select.select([server], [], [], 15)[0]:
            server.handle_request()
  '';
in
{
  systemd.sockets.reports.socketConfig = {
    ListenStream = "/run/reports.sock";
    SocketGroup = "gate";
    SocketMode = "0660";
  };

  systemd.services.reports.serviceConfig = {
    DynamicUser = true;
    ExecStart = "${pkgs.python3}/bin/python ${reports}";
  };

  services.gate.upstreams.reports = {
    endpoints = [ { systemdSocket = "reports"; } ];
    ioTimeout = "30s";
  };
  services.gate.virtualHosts.localhost.locations."/reports".proxyTo = "reports";
}
