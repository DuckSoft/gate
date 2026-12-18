A host on any HTTPS listener needs exactly one certificate source.
Leave all three unset for an HTTP-only site.

| Source | Requirement |
| --- | --- |
| `useACMEHost` | An existing entry in `security.acme.certs` covering the host and aliases. |
| `files` | A readable certificate chain and private key. Grant the service access with `readGroup` if needed. |
| `tailscale` | Enable Tailscale and HTTPS certificates. Use the node’s `.ts.net` hostname without aliases. Listener binding is a [separate choice](/gate/reference/transports/#tailscale). |

```nix
services.gate.virtualHosts."app.example.net".tls.useACMEHost = "app.example.net";
security.acme.certs."app.example.net".reloadServices = [ "gate.service" ];
```

This fragment assumes ACME account and challenge settings are already in
place. Reload `gate.service` after replacing external certificate files.
For certificates presented by a backend see [Upstream TLS](/gate/reference/upstreams/tls/).
