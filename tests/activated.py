"""HTTP fixture that accepts systemd's listener and exits after two idle seconds."""

import os
import select
import socket
import time
from http.server import BaseHTTPRequestHandler
from socketserver import UnixStreamServer


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        body = (os.environ["INVOCATION_ID"] + "\n").encode()
        self.send_response(200)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *args):
        pass  # An unnamed Unix peer has no IP address for the default logger.


assert int(os.environ["LISTEN_PID"]) == os.getpid()
assert os.environ["LISTEN_FDS"] == "1"
with UnixStreamServer("", Handler, bind_and_activate=False) as server:
    server.socket.close()
    server.socket = socket.socket(fileno=3)
    time.sleep(0.5)  # Let concurrent requests queue before the first accept.
    while select.select([server], [], [], 2)[0]:
        server.handle_request()
