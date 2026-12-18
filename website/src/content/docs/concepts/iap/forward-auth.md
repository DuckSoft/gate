---
title: Forward authentication
description: How Gate delegates authentication and authorization to an external HTTP check service such as OAuth2 Proxy.
---

Forward authentication lets an existing HTTP authentication service (such as
OAuth2 Proxy, Authelia, or a custom internal checker) remain in charge of sign-in
and session management while Gate enforces access per route.

## Request flow

When a request matches a route using a `forwardAuth` access policy, Gate sends
an HTTP `GET` request to `checkUrl` (over TCP or an optional `unixSocket`) with
redirects disabled, no proxy, and a fixed **5-second timeout**:

### Headers sent to the check endpoint

| Header | Value |
| --- | --- |
| `X-Original-Url` | `{host.publicOrigin}{canonical_path}{query}` |
| `X-Forwarded-Uri` | `{canonical_path}{query}` |
| `X-Forwarded-Host` | Request authority |
| `X-Forwarded-Proto` | `https` (protected hosts are always HTTPS) |
| `X-Auth-Request-Redirect` | Same as `X-Original-Url` |
| `X-Real-Ip`, `X-Forwarded-For` | Client IP address |
| `Cookie` | Application cookies from the client (with any `__Host-gate-*` cookies stripped) |

### Handling the check response

| Check status | Gate behavior |
| --- | --- |
| `2xx` | Allows the request. Any `Set-Cookie` headers from the check response (excluding `__Host-gate-*`) are preserved and appended to the final upstream response. |
| `401` | If the route has `unauthenticated = "redirect"`, is not a WebSocket upgrade, and the method is `GET` or `HEAD`, redirects (`302`) to `{loginPath}?rd={url_encoded_original_url}`. Otherwise returns `401`. |
| `403` | Returns `403 Forbidden`. |
| Any other status (`3xx`, `5xx`) or transport error / timeout | Returns `503 Service Unavailable`. |

### Identity forwarding (`passIdentity`)

When `passIdentity = true` is set on a `forwardAuth` policy, Gate reads the
`X-Auth-Request-User` header from the `2xx` check response:

- If `X-Auth-Request-User` is present and non-empty UTF-8, Gate injects
  `X-Gate-Issuer: <policy-name>` and `X-Gate-Subject: <user>` into the upstream
  request.
- If `X-Auth-Request-User` is missing or empty, Gate **denies the request with
  `403 Forbidden`** rather than forwarding an unauthenticated identity.

All incoming `X-Auth-Request-*` headers from the client are stripped before
proxying upstream.

## No caching

Gate does **not** cache forward-authentication decisions. Every request on a
`forwardAuth`-protected route makes a live `GET` request to `checkUrl`. Run the
check service locally (ideally over a Unix socket via `unixSocket`) to keep
latency low.

## Native OIDC vs. forward authentication

| Property | Native OIDC | Forward authentication |
| --- | --- | --- |
| Per-request network hop to auth service | None (local `redb` lookup, except on-demand renewal) | Live `GET` on every request (5s timeout) |
| Session storage | Managed by Gate (`sessions.redb`) | Managed by external service |
| Multiple policies on one host | Allowed if all share one OIDC provider | Allowed (multiple `forwardAuth` policies may share a host) |
| Browser `302` redirect check | Requires `Accept: text/html` + `GET`/`HEAD` | Requires `GET`/`HEAD` (does not inspect `Accept`) |
| Maturity | Highly experimental | Stable delegation mechanism |

## See also

- [Forward authentication reference](/gate/reference/access-policies/forward-auth/)
- [Authentication and authorization](/gate/concepts/iap/authentication-and-authorization/)
