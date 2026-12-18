Supply a nonempty list. Each entry describes one TCP destination or one
Unix socket. Keep the scheme on the [pool](/gate/reference/upstreams/).

```nix
services.gate.upstreams = {
  dashboard.endpoints = [ { address = "127.0.0.1"; port = 3000; } ];
  reports.endpoints = [ { unix = "/run/reports/http.sock"; } ];
};
```

A Unix socket requires plain HTTP and an absolute path. Give Gate permission
to reach the socket through [supplementary groups](/gate/reference/general/).
For HTTPS use TCP and set the [server name](/gate/reference/upstreams/tls/).
