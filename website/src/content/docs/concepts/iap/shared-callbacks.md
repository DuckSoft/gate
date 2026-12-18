---
title: Shared callbacks
description: How Gate lets multiple virtual hosts share a single registered OIDC redirect URI using a server-side ticket handoff.
---

By default, each virtual host protected by native OIDC uses its own redirect URI
(`https://<host>/_gate/oidc/callback`). When one Gate instance fronts many
applications under the same OIDC client, registering every host's callback URL
at the identity provider becomes tedious.

Configuring `oidc.providers.<name>.sharedCallback = { host = "..."; path = "/..."; }`
lets every host using that provider share a single registered redirect URI while
keeping session cookies strictly host-only (`__Host-gate-session`).

## Handoff flow

Suppose `app.example.net` uses provider `corp` with `sharedCallback` set to host
`login.example.net` and path `/oauth2/callback`:

```text wrap=false
Browser                    app.example.net         login.example.net        Identity Provider
  │                              │                         │                        │
  ├─ GET / ─────────────────────►│                         │                        │
  │◄─ 302 IdP + browser cookie ──┤ (stores state in redb)  │                        │
  │                                                                                 │
  ├─ Sign in (redirect_uri = https://login.example.net/oauth2/callback) ───────────►│
  │◄─ 302 https://login.example.net/oauth2/callback?state=...&code=... ─────────────┤
  │                                                                                 │
  ├─ GET /oauth2/callback?state=...&code=... ─────────────►│                        │
  │                                                        │ (consumes state,       │
  │                                                        │  stores code in redb,  │
  │                                                        │  mints ticket)         │
  │◄─ 303 https://app.example.net/_gate/oidc/callback?ticket=... ───────────────────┤
  │                                                                                 │
  ├─ GET /_gate/oidc/callback?ticket=... ─────────────────►│ (verifies ticket +     │
  │  (sends __Host-gate-browser) │                         │  browser cookie,       │
  │                              ├─ POST token_endpoint (code + PKCE verifier) ────►│
  │                              │◄─ ID token (+ refresh token) ────────────────────┤
  │◄─ 303 / + __Host-gate-session┤                                                  │
```

1. `app.example.net` sets `__Host-gate-browser`, stores the pending login
   (including PKCE verifier, `nonce`, and `SHA-256(browser_token)`) under
   `SHA-256(state)` in `sessions.redb`, and redirects to the IdP with
   `redirect_uri = https://login.example.net/oauth2/callback`.
2. After sign-in, the IdP redirects the browser to `login.example.net`.
3. Gate matches the `sharedCallback` path **before** any application routes on
   `login.example.net` (requiring `GET`, returning `405` otherwise).
4. Gate atomically removes the `state` record, verifies it has not expired and
   has not already been handed off, looks up the originating host from compiled
   `SITE.hosts` via its site binding, stores the OAuth `code` server-side inside
   the pending record, and re-inserts it under `SHA-256(ticket)` (32 random
   bytes, preserving the original 300-second deadline).
5. `login.example.net` responds with `303 See Other` to
   `https://app.example.net/_gate/oidc/callback?ticket=<ticket>`.
6. `app.example.net` reads its own `__Host-gate-browser` cookie, atomically
   consumes `ticket`, verifies that the browser token hash and site binding
   match, exchanges the server-side `code` + PKCE verifier with the IdP, and
   sets `__Host-gate-session` on `app.example.net`.

## Security properties

- **Authorization code stays server-side:** the OAuth `code` is never placed in
  the cross-host redirect URL back to `app.example.net`; only the single-use
  `ticket` is transmitted.
- **No wildcard cookies:** every application host keeps its own host-only
  `__Host-gate-session` and `__Host-gate-browser` cookies.
- **Login CSRF prevention:** redeeming a `ticket` requires the originating
  host's `__Host-gate-browser` cookie. Shared-callback hosts reject direct
  `?code=` callbacks on `/_gate/oidc/callback`, and non-shared hosts reject
  `?ticket=`.
- **No open redirects:** the target origin for the `303` handoff is resolved
  strictly from Gate's compiled `SITE.hosts` table, never from user input.

## Configuration constraints

Nix enforces these rules at evaluation time:

- `sharedCallback.host` must be a configured HTTPS `virtualHost`.
- `sharedCallback.path` must match `(/[a-zA-Z0-9_-]+)+`, must not be under
  `/_gate/`, and must be unique across all providers.
- Because the callback host and all application hosts share the same local
  `sessions.redb`, they must run on the **same Gate instance**.

## See also

- [Shared callback reference](/gate/reference/oidc/providers/shared-callback/)
- [OIDC clients and providers](/gate/concepts/iap/oidc-providers/)
- [Sessions and renewal](/gate/concepts/iap/sessions/)
