These options apply to the connection **from Gate to the backend**.
The certificate served to browsers belongs under
[Host TLS](/gate/reference/virtual-hosts/tls/).

```nix
services.gate.upstreams.dashboard = {
  protocol = "https";
  endpoints = [ { address = "192.0.2.10"; port = 8443; } ];
  tls.serverName = "dashboard.internal.example.net";
  hostHeader = "dashboard.internal.example.net";
};
```

The address selects the TCP destination, `serverName` identifies the TLS
peer, and `hostHeader` selects the HTTP site. Set `caFile` for a private
trust bundle. Leave `serverName` empty for plain HTTP.
