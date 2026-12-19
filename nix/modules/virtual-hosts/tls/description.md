A host on any HTTPS listener needs exactly one certificate source.
Leave all four unset for an HTTP-only site.

| Source | Requirement |
| --- | --- |
| `enableACME` | Declare the certificate for this host and aliases using DNS-01. Set `security.acme.defaults.dnsProvider` or the per-certificate equivalent. |
| `useACMEHost` | An existing entry in `security.acme.certs` covering the host and aliases. |
| `files` | A readable certificate chain and private key. Grant the service access with `readGroup` if needed. |
| `tailscale` | Enable Tailscale and HTTPS certificates. Use the node’s `.ts.net` hostname without aliases. Listener binding is a [separate choice](/gate/reference/transports/#tailscale). |

<!-- gate:main -->

This fragment assumes ACME account and challenge settings are already in
place. Both ACME sources grant Gate group access and subscribe to immediate
reloads on renewal. Reload `gate.service` after replacing external certificate files.
For certificates presented by a backend see [Upstream TLS](/gate/reference/upstreams/tls/).
