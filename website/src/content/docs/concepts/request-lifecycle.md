---
title: Request lifecycle
description: How Gate accepts a connection, resolves host and route, enforces access controls, and produces a response.
---

Every request reaching Gate passes through a fixed sequence of stages. The host
and route tables are compiled into the binary at Nix build time, so Gate makes
routing, policy and header decisions without reading configuration files on the
request path.

```text wrap=false
Client connection (TCP/TLS or QUIC/UDP)
  │
  ├─► Plain HTTP on TLS port (if redirectPlainHTTP) ──► 307 redirect / 400
  ├─► TLS handshake + SNI resolution (rustls)       ──► BoundHost
  │
  ▼
Request binding (authority, SNI/port match, path canonicalization)
  │
  ├─► HTTP-01 on a configured port 80 host          ──► Challenge response
  ├─► Host redirect (HTTP→HTTPS or alias→canonical) ──► 301/302/307/308 or 403
  ├─► Shared OIDC callback path                     ──► 303 handoff / 401 / 503
  ├─► Built-in /_gate/oidc/* endpoints              ──► start / callback / logout
  │
  ▼
Compiled route selector (TDFA / DFA)                ──► 404 on miss
  │
  ▼
Request checks (IP allowlist, Origin/Sec-Fetch-Site, maxBodyBytes, signedLink, WebSocket)
  │
  ▼
Authorization (public, native OIDC, or forwardAuth) ──► 302 login / 401 / 403 / 503
  │
  ▼
Action dispatch
  ├─► file / metrics / redirect / returnStatus      ──► Local response
  └─► proxyTo ──► Upstream peer + header filtering  ──► Backend ──► Response filtering
  │
  ▼
Access log (gate::access, if enabled)
```

## 1. Connection accept and framing

Gate handles three downstream transports on the same `ProxyHttp` pipeline:

- **HTTP/1.1 and HTTP/2 over TCP/TLS** are accepted by Cloudflare Pingora. On
  HTTPS listeners, Pingora negotiates ALPN (`h2` or `http/1.1`) using rustls and
  stores the SNI-resolved host in the connection digest.
- **Plain HTTP on an HTTPS port** (when `redirectPlainHTTP = true`) is
  intercepted before TLS by inspecting the first byte with a 5-second timeout.
  If the byte is an ASCII uppercase letter, Gate parses the HTTP/1 request
  headers (up to 32 KiB and 100 headers) and replies with `307 Temporary
  Redirect` to the host's canonical `publicOrigin` (or `400 Bad Request` on
  malformed input). Otherwise the byte is rewound and TLS proceeds normally.
- **HTTP/3 over QUIC** (experimental, when `http3 = true`) is accepted by Quinn
  over UDP with TLS 1.3 and ALPN `h3`. Gate validates HTTP/3 framing rules
  (requiring `https` scheme, valid authority, no `CONNECT`, and valid
  `Content-Length`), attaches the SNI-resolved host to request extensions, and
  hands the stream into Pingora's custom downstream session interface.

For HTTP/1.1 connections, `early_request_filter` caps the downstream keep-alive
idle timeout to the listener's configured `http1IdleTimeout`.

## 2. Host binding and path canonicalization

Before routing, Gate validates the request headers and binds the request to one
virtual host:

1. **Header limits.** Requests exceeding 32 KiB of total header bytes or 100
   headers are rejected with `431 Request Header Fields Too Large`.
2. **Authority validation.** Gate requires a valid authority without `@`. If
   both `:authority` and `Host` are present, they must match; duplicate `Host`
   headers are rejected with `400 Bad Request`.
3. **Host and SNI match.** On HTTPS listeners, the authority hostname must match
   the TLS SNI hostname case-insensitively (`421 Misdirected Request` on
   mismatch). On HTTP listeners, Gate looks up the hostname in the listener's
   host table. The port, if specified, must match the host's `publicOrigin` port
   (or the listener's local port when redirecting HTTP to HTTPS), otherwise Gate
   returns `421`.
4. **Canonical path.** Gate validates and normalizes the request path (rejecting
   `//`, `.`, `..`, `\`, control characters, and encoded `%25`, `%2F`, `%5C`).
   Malformed paths fail with `400`. The raw query string is kept separate.

When [NixOS ACME uses HTTP-01](/gate/reference/virtual-hosts/tls/), Gate
answers GET and HEAD requests for challenge tokens under
`/.well-known/acme-challenge/` on port 80 for the declared host and aliases.
This happens before redirects so the CA can validate the first certificate.

If the request arrived on an HTTP listener for a host with `forceSSL = true`, or
used a `serverAliases` name instead of the canonical hostname, Gate redirects to
`publicOrigin` using `redirectStatus`. Unsafe methods (anything other than `GET`
or `HEAD`) are rejected with `403` unless `redirectUnsafeMethods = true`.

## 3. Reserved callback and authentication endpoints

Two kinds of endpoints run before application route selection:

- **Shared OIDC callbacks.** If the canonical path matches a `sharedCallback`
  registered on this host, Gate handles the `GET` handoff directly (returning
  `405` for other methods).
- **Built-in `/_gate/*` endpoints.** Any path equal to `/_gate` or starting with
  `/_gate/` is reserved. If the host has a native OIDC provider, Gate serves
  `/_gate/oidc/start`, `/_gate/oidc/callback`, and `/_gate/oidc/logout`; all
  other `/_gate/*` paths return `404`. Application locations cannot declare a
  `_gate` segment.

## 4. Route selection

Gate runs the host's compiled selector on the canonical path in a single pass.
If no route matches, Gate returns `404`. See [Routing and
precedence](/gate/concepts/routing/) for how exact paths, regex patterns,
segment prefixes, and exclusions interact.

## 5. Request policy checks

Once a route is selected, Gate enforces its pre-authorization controls in order:

1. **Client IP allowlist** (`clientNetworks`): rejects non-matching peer
   addresses with `403`.
2. **Cross-site and origin headers:** rejects `Sec-Fetch-Site: cross-site` when
   `rejectCrossSite = true`, and enforces `originPolicy` (`same-origin` or
   `same-origin-or-absent`) against the host's `publicOrigin` (`403`).
3. **Request body limit** (`maxBodyBytes`): rejects requests whose
   `Content-Length` exceeds the limit with `413` here, and continues enforcing
   the byte count while streaming body chunks (`request_body_filter`).
4. **Signed links** (`signedLink`): verifies the `md5` signature (`403` if
   invalid) and `expires` timestamp (`410` if expired). See [Signed
   links](/gate/concepts/signed-links/).
5. **WebSocket upgrades:** if an `Upgrade` header is present, the route must
   have `websocket = true` and the header value must be `websocket`
   (case-insensitive), otherwise Gate returns `400`.

## 6. Authorization

If the route resolves to an access policy (either directly or inherited from the
virtual host), Gate runs that policy's backend:

- **Native OIDC** validates `__Host-gate-session`, renews on demand if due,
  evaluates the compiled `allow` predicate, and enforces `Origin == publicOrigin`
  on WebSocket upgrades and non-`GET`/`HEAD`/`OPTIONS` requests when
  `originPolicy = "default"`.
- **Forward authentication** sends a `GET` check to `checkUrl` with forwarded
  request metadata and non-gate cookies.

A denial (`401`, `403`, `503`) or login redirect (`302`) ends the request
immediately. Gate never falls back to another route after a denial. See
[Authentication and
authorization](/gate/concepts/iap/authentication-and-authorization/).

## 7. Action dispatch and upstream proxying

Gate executes the route's single action:

- **[`file`](/gate/reference/virtual-hosts/actions/#serving-files)** selects a
  representation from the store manifest or opens a runtime file with `openat2`.
  Gate checks the ETag and byte range before streaming the response.
- **[`metrics`](/gate/reference/virtual-hosts/locations/#prometheus-metrics)**
  reads the selected counters and histograms and returns Prometheus text.
- **`redirect`**: expands any captures and `{path}`, validates the target, and
  replies with the configured 3xx status and `Location`.
- **`returnStatus`**: replies immediately with the configured status code.
- **`proxyTo`**: computes the upstream path (`Preserve`, `Strip`, or `Rewrite`),
  selects an endpoint from the upstream pool (single or lock-free round-robin),
  and forwards the request through Pingora.

Local replies generated by Gate always include `Cache-Control: no-store`,
`Referrer-Policy: no-referrer`, and `Alt-Svc` (on HTTP/3 listeners).

### Upstream request and response filtering

Before sending a proxied request upstream, Gate:

- Strips hop-by-hop headers nominated in `Connection` (returning `400` if
  `host`, `content-length`, or `transfer-encoding` is nominated).
- Strips spoofable proxy and identity headers: `X-Forwarded-*`,
  `X-Auth-Request-*`, `X-Gate-*`, `Forwarded`, `X-Real-Ip`, `X-User`,
  `X-Email`, `Proxy-Authorization`, `Proxy-Connection`, `Connection`,
  `Keep-Alive`, and `Upgrade`.
- Strips `__Host-gate-*` cookies from `Cookie`, and removes `Authorization` on
  protected routes unless `passAuthorization = true`.
- Injects `X-Real-Ip`, `X-Forwarded-For`, `X-Forwarded-Proto`,
  `X-Forwarded-Host`, `X-Forwarded-Port`, `X-Forwarded-Server`, and—when
  `passIdentity = true`—`X-Gate-Issuer` and `X-Gate-Subject`.
- Applies `dropRequestHeaders`, `upstreamOrigin`, and `requestHeaders`.

When the upstream response returns, Gate:

- Adds `Alt-Svc` if HTTP/3 is enabled on the listener.
- Drops any upstream `Set-Cookie` header whose name starts with `__Host-gate-*`.
- Rewrites remaining `Set-Cookie` headers with `Secure; HttpOnly;
  SameSite=Strict` when `strictCookies = true`.
- Appends any `Set-Cookie` headers captured from forward authentication and
  applies `responseHeaders`.

## 8. Logging

If `services.gate.accessLog = true`, Gate logs one line per completed request to
the `gate::access` target containing the listener name, host name, matched route
pattern, and status code. Raw URLs, query parameters, OIDC codes, and signed
link tokens are intentionally excluded.

## See also

- [Routing and precedence](/gate/concepts/routing/)
- [Virtual hosts reference](/gate/reference/virtual-hosts/)
- [Route actions reference](/gate/reference/virtual-hosts/actions/)
