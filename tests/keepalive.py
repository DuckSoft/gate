"""Check Gate's HTTP/1 client-side idle timeout without automatic reconnection."""

import http.client
import socket
import sys
import time
from contextlib import ExitStack
from pathlib import Path


def connect():
    return socket.create_connection(("127.0.0.1", 8099), timeout=6)


def request(sock, path="/health", version="1.1", connection=None):
    headers = f"Connection: {connection}\r\n" if connection else ""
    sock.sendall(
        f"GET {path} HTTP/{version}\r\nHost: edge.test:8099\r\n{headers}\r\n".encode()
    )
    with http.client.HTTPResponse(sock) as response:
        response.begin()
        assert response.status == (204 if path == "/health" else 200), response.status
        return response.read()


# A ceiling must never re-enable reuse. Expect EOF before the 2s idle timeout.
for version, connection in [("1.0", None), ("1.1", "close")]:
    with connect() as sock:
        request(sock, version=version, connection=connection)
        sock.settimeout(1)
        assert sock.recv(1) == b""

# Hold the clients open even after EOF. Only Gate can release its end.
fds = Path("/proc") / sys.argv[1] / "fd"
baseline = fds.stat().st_size
with ExitStack() as stack:
    clients = [stack.enter_context(connect()) for _ in range(12)]
    for sock in clients:
        request(sock)
    assert fds.stat().st_size >= baseline + len(clients) - 1
    for sock in clients:
        assert sock.recv(1) == b""
    assert fds.stat().st_size <= baseline + 1

# Each response starts a fresh idle interval. Alternate proxy and local
# responses on the original socket and cross the first interval's deadline.
with connect() as sock:
    assert request(sock, "/") == b"from backend"
    time.sleep(1.2)
    request(sock, connection="keep-alive")
    time.sleep(1.2)
    assert request(sock, "/") == b"from backend"
    assert sock.recv(1) == b""
