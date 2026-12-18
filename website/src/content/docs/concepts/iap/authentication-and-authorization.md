---
title: Authentication and authorization
description: How Gate separates identity verification from route authorization across native OIDC and forward authentication.
---

:::caution[Experimental feature]
Gate's native identity-aware proxy (IAP) is **highly experimental** and still
under design. Options and authorization behavior may change between releases.
Test both allowed and denied requests against your identity provider before
deploying or upgrading.
:::

Gate protects applications without their own sign-in by pairing a compiled
routing decision with a named **access policy** under
`services.gate.accessPolicies.<name>`. Every access policy uses exactly one of
two backends:

- **Native OIDC (`oidc`):** Gate acts as the OpenID Connect relying party,
  stores sessions locally in `sessions.redb`, and evaluates compiled
  authorization predicates locally on each request.
- **Forward authentication (`forwardAuth`):** Gate delegates authentication and
  authorization to an external HTTP service (such as OAuth2 Proxy) on every
  protected request.

## Policy attachment and inheritance

Each virtual host sets a default `access` policy (`"public"` or a named policy).
Every route under `locations` or `patterns` inherits the host's policy unless it
sets its own `access`:

- Overriding `access` on a route **replaces the entire policy**, including
  `passIdentity`.
- Setting `access = "public"` on a specific route (such as `/healthz`) exempts
  only that route while leaving the rest of the host protected.
- Every virtual host with at least one protected route **must** be served over
  HTTPS.

### Single-provider invariant per host

All non-public routes on a single virtual host must share the same
authentication boundary:

- You may combine multiple native OIDC policies on one host (for example,
  `staff` on `/` and `admins` on `/admin`), provided they all reference the
  **same** `oidc.providers.<name>`.
- You cannot mix two different OIDC providers on one host, and you cannot mix
  native OIDC with `forwardAuth` on the same host.

## Authentication vs. authorization

In native OIDC mode, Gate treats authentication and authorization as distinct
steps:

1. **Authentication** establishes *who* the caller is by validating the
   `__Host-gate-session` cookie against `sessions.redb` (renewing the session on
   demand if due).
2. **Authorization** decides *whether* that identity may access the matched
   route by calling the route policy's compiled Rust `allow` predicate against
   the session's verified subject and extracted claims.

| Request state | Native OIDC response | Forward auth response |
| --- | --- | --- |
| Signed out, browser navigation | `302` redirect to OIDC authorize URL | `302` redirect to `loginPath?rd=<url>` |
| Signed out, API / WebSocket / non-browser | `401 Unauthorized` | `401 Unauthorized` |
| Signed in, policy denies | `403 Forbidden` | `403 Forbidden` |
| Auth backend / store unavailable | `503 Service Unavailable` | `503 Service Unavailable` |

### When Gate redirects vs. returns 401

A route's `unauthenticated` option controls whether signed-out callers can be
redirected (`"redirect"`, default) or always receive `401` (`"status401"`). Even
when `unauthenticated = "redirect"`, Gate only issues a `302` login redirect for
interactive page navigations:

- **Native OIDC** redirects only when the route is not `"status401"`, the
  request is not a WebSocket upgrade, the method is `GET` or `HEAD`, **and** the
  `Accept` header contains `text/html`. Requests from `curl` or `fetch` without
  `text/html` receive `401`.
- **Forward authentication** redirects when the route is not `"status401"`, the
  request is not a WebSocket upgrade, and the method is `GET` or `HEAD` (it does
  not inspect `Accept`).

### No fallback after denial

Route selection completes before authorization runs. If a request matches
`/admin` and fails authorization (`401` or `403`), Gate terminates the request
immediately. It never re-evaluates broader routes such as `/`.

## Built-in CSRF and Origin guard on native OIDC

Because native OIDC relies on a session cookie (`__Host-gate-session`), Gate
automatically enforces same-origin protection on state-changing requests:

When a route uses native OIDC and keeps `originPolicy = "default"`, Gate
requires `Origin == host.publicOrigin` on all **WebSocket upgrades** and on any
HTTP method other than `GET`, `HEAD`, and `OPTIONS`, returning `403` if the
header is missing or mismatched.

## Passing identity to upstreams

Gate strips all incoming `X-Gate-*`, `X-Auth-Request-*`, `X-Forwarded-*`,
`X-Real-Ip`, `X-User`, `X-Email`, and `__Host-gate-*` cookies before forwarding
to a backend. On protected routes, Gate also strips the incoming `Authorization`
header unless `passAuthorization = true` is set on the route.

With `passIdentity = true`, Gate sends two **Gate-specific HTTP headers** to
the upstream. OpenID Connect standardizes the `iss` and `sub` claims. Gate
chooses the header names. Configure the application to read both headers
and accept them only from Gate.

| Header | Native OIDC value | Forward auth value |
| --- | --- | --- |
| `X-Gate-Issuer` | `provider.issuer` URL | Access policy name |
| `X-Gate-Subject` | Verified OIDC `sub` claim | `X-Auth-Request-User` from check endpoint (`403` if missing or empty) |

Gate does **not** forward group lists or arbitrary claims as HTTP headers.
Applications that need authorization decisions should let Gate enforce them via
route policies, or perform their own lookup keyed by `X-Gate-Issuer` and
`X-Gate-Subject`.

## See also

- [Access policies reference](/gate/reference/access-policies/)
- [OIDC clients and providers](/gate/concepts/iap/oidc-providers/)
- [Forward authentication](/gate/concepts/iap/forward-auth/)
