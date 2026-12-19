---
title: TLS and certificate management
description: How Gate terminates TLS with rustls, resolves SNI certificates, validates chains, reloads renewals without restart, and connects to HTTPS upstreams.
---

Gate terminates TLS using `rustls` backed by the `aws-lc-rs` cryptographic
provider. Certificate issuance and renewal are delegated to external tools—such
as NixOS ACME or `tailscale cert`—while Gate handles validation, SNI selection,
and zero-restart hot reloading.

## Downstream TLS and SNI selection

Every virtual host attached to at least one `protocol = "https"` listener must
configure exactly one TLS certificate source under `virtualHosts.<name>.tls`.
Hosts attached only to `http` listeners cannot configure TLS.

During a TLS handshake, Gate's `Resolver` inspects the client's SNI hostname,
looks it up in the listener's compiled host table, and returns the matching
certificate pair:

- **HTTP/1.1 and HTTP/2 (TCP):** negotiated via ALPN (`h2`, `http/1.1`) using
  rustls defaults.
- **HTTP/3 (QUIC/UDP, experimental):** restricted to **TLS 1.3** with ALPN `h3`,
  sharing the exact same certificate cache and SNI resolver.

After the handshake completes, Gate binds the negotiated host to the connection.
Every HTTP request on that connection must carry a `Host`/`:authority` matching
the negotiated hostname (case-insensitively), or Gate rejects it with `421
Misdirected Request`.

## Certificate sources

Gate supports four mutually exclusive ways to supply PEM files for a host:

| Source | Option | How certificates reach disk |
| --- | --- | --- |
| Automatic DNS-01 or HTTP-01 | `tls.enableACME = true` | Declare a NixOS ACME certificate covering the host and its aliases. Both ACME options subscribe to renewal reloads. |
| NixOS ACME | `tls.useACMEHost` | References an entry in `security.acme.certs`. Gate reads `fullchain.pem` and `key.pem` from that directory and adds the cert's group to `gate.service`'s `SupplementaryGroups`. |
| Tailscale | `tls.tailscale = true` | Nix generates `gate-tailscale-certs@<host>.{service,timer}` running `tailscale cert` into `/var/lib/gate-tailscale/<host>/` and sets `services.tailscale.permitCertUid = "gate"`. Requires a `.ts.net` hostname and no `serverAliases`. |
| Manual files | `tls.files` | Explicit `fullchainFile` and `keyFile` paths with an optional `readGroup` for service access. Set `tls.trustBundleFile` separately for a private CA. |

Gate itself contains no ACME or Tailscale protocol client.

## Validation on load and expiry enforcement

Whenever Gate loads or reloads a certificate pair, it performs strict checks
before activating it:

1. **Chain and trust anchor.** The leaf certificate is verified against
   `tls.trustBundleFile` (if configured) or the host's native trust store
   (`SSL_CERT_FILE`, set by the NixOS module to `config.security.pki.caBundle`).
2. **Hostname coverage.** The leaf SANs must cover the virtual host's canonical
   name and every entry in `serverAliases`.
3. **Private key match.** The private key must match the leaf certificate's
   public key.
4. **Validity window.** Gate parses every certificate in the chain and records
   the tightest `[valid_from, valid_until)` interval.

Hosts that share identical `(fullchain, key, roots)` paths are deduplicated into
a single in-memory pair.

:::caution[Expired certificates are refused at handshake time]
On every TLS handshake, Gate checks `valid_from <= now < valid_until`. If a
certificate expires without being renewed, Gate refuses to serve it and the
handshake fails rather than presenting an expired certificate.
:::

## Zero-restart certificate reloads

Gate reloads certificate files without dropping connections or restarting
`gate.service` through two mechanisms:

- **Periodic background refresh:** a background thread calls
  `Certificates::refresh()` every **60 seconds**.
- **On-demand reload:** running `gate reload-certificates` (or `systemctl reload
  gate.service`) triggers an immediate synchronous refresh over
  `/run/gate/control.sock`.

Reloads are atomic per host. If a renewed file is temporarily unreadable,
corrupt, or fails validation, Gate logs a warning and keeps the previously
loaded valid pair active.

## Upstream TLS

Connections from Gate to backend pools are independent of downstream TLS: a
public HTTPS virtual host can proxy to a plain HTTP loopback or Unix-socket
backend, or to an HTTPS backend.

For `protocol = "https"` upstreams:

- `tls.serverName` is required and sets the SNI hostname and certificate
  verification identity.
- `tls.caFile` optionally supplies a custom CA bundle for verifying private or
  self-signed backend certificates.
- Unix-socket endpoints (`unix`) are always plain HTTP.

## See also

- [Host TLS reference](/gate/reference/virtual-hosts/tls/)
- [Upstream TLS reference](/gate/reference/upstreams/tls/)
- [Certificate renewal operations](/gate/operations/certificates/)
