A host on any HTTPS listener needs exactly one certificate source.
Leave all four unset for an HTTP-only site.

| Source | Requirement |
| --- | --- |
| `enableACME` | Declare the certificate for this host and aliases. Use DNS-01 when a DNS provider is configured, otherwise HTTP-01. |
| `useACMEHost` | An existing entry in `security.acme.certs` covering the host and aliases. |
| `files` | A readable certificate chain and private key. Grant the service access with `readGroup` if needed. |
| `tailscale` | Enable Tailscale and HTTPS certificates. Use the node’s `.ts.net` hostname without aliases. Listener binding is a [separate choice](/gate/reference/transports/#tailscale). |

<!-- gate:main -->

Configure the account in `security.acme.defaults`. Set `dnsProvider`
there or per certificate for DNS-01. For HTTP-01 include an HTTP listener
on port 80 and set `forceSSL = true`. The CA must be able to reach every
name. Gate serves GET and HEAD for single challenge tokens under
`/.well-known/acme-challenge/` before redirecting to HTTPS. No port or
firewall rule is added automatically.

Both ACME sources grant Gate group access and subscribe to immediate
reloads on renewal. Reload `gate.service` after replacing external certificate files.
For certificates presented by a backend see [Upstream TLS](/gate/reference/upstreams/tls/).
