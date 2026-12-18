---
title: Sessions and renewal
description: How Gate stores OIDC sessions in redb, enforces idle and absolute limits, encrypts refresh grants, handles on-demand renewal, and implements logout.
---

After a successful OIDC login, Gate issues an opaque session cookie and keeps
all identity and renewal state locally in `$STATE_DIRECTORY/sessions.redb`
(powered by `redb`, an embedded transactional key-value store).

## Session cookies and configuration binding

Gate sets a host-only cookie named `__Host-gate-session`:

```text
__Host-gate-session=<43-char base64url token>; Path=/; Secure; HttpOnly; SameSite=Lax; Max-Age=<seconds>
```

- The cookie value is 32 random bytes from `OsRng`. It is **opaque** (not a
  JWT and contains no user data).
- Gate stores sessions in `sessions.redb` keyed by `SHA-256(token)`, so a
  database dump alone cannot be replayed as session cookies.
- `__Host-gate-*` cookies are stripped from upstream requests and blocked from
  upstream `Set-Cookie` responses.

Every session is tagged with a **site binding** hash computed from:
`host.origin`, `provider.issuer`, `provider.clientId`, the claim schema hash,
`provider.scopes`, `provider.signingAlgorithm`, and the callback origin and
path. Changing any of those settings invalidates existing sessions
automatically; changing only `allow` rules or `claimsRequest` preserves them.

## Absolute and idle lifetimes

Under `oidc.providers.<name>.session`, Gate enforces two independent limits:

- **`maxAge` (default `"7d"`):** hard absolute lifetime from initial login
  (`started + maxAge`). Neither activity nor token renewal extends `maxAge`.
  When no refresh token is stored, the session also ends at `id_token.exp`.
- **`idleTimeout` (default `"24h"`):** maximum time since the last HTTP request
  on that session. Activity timestamps are batched in memory and flushed to
  `sessions.redb` every 5 seconds (or immediately when 256 sessions are dirty),
  and expired sessions are pruned every 300 seconds.

Tightening `maxAge` or `idleTimeout` in Nix takes effect immediately on the next
lookup, even for sessions created under longer limits.

:::note[WebSocket sessions]
Gate verifies the session and `allow` predicate when a WebSocket connection
upgrades. Frames on an already-open WebSocket do not update `idleTimeout`, and
Gate does not terminate open WebSockets when a session expires.
:::

## Encrypted refresh grants

When `session.refresh.enable = true` (default) and the provider returns a
refresh token, Gate encrypts the refresh grant before storing it in a separate
`oidc_grants_v1` table:

- Key derivation: `HKDF-SHA256(salt="gate/oidc", ikm=client_secret, info="refresh-grant/v1")`
  produces a 32-byte **AES-256-GCM** key.
- Each grant is sealed with a fresh 12-byte random nonce and associated data
  (AAD) binding it to both the site configuration hash and the session key hash.
- Rotating `clientSecretFile` makes previously stored refresh grants
  undecryptable; affected sessions expire cleanly at their next renewal and
  prompt the user to sign in again.

## On-demand single-flight renewal

Gate renews sessions **purely on demand**—idle sessions are never refreshed in
the background.

A session becomes due for renewal at:

```text
refresh_at = valid_until - min(beforeExpiry, (valid_until - now) / 2)
```

Clamping `beforeExpiry` (default `"2m"`) to half the remaining token lifetime
prevents continuous refresh loops on short-lived ID tokens.

When a request hits a due session:

1. **Single-flight deduplication:** concurrent requests for the same session
   share one in-flight renewal task.
2. **Detached execution:** the renewal task outlives the initiating HTTP
   request so a client disconnect cannot discard a rotated refresh token.
3. **Strict refresh verification:** Gate requires a fresh signed ID token and
   checks signature, `iss`, `aud`, `azp` (including whether `azp` presence
   matches the original grant), `exp > now`, unchanged `sub`, unchanged
   `auth_time` (if present in both), and matching `nonce` (if present).
4. **Refresh token rotation safety:** if the provider rotates the refresh token
   and a subsequent UserInfo call fails or times out, Gate still commits the new
   encrypted refresh grant while keeping the previous identity and `valid_until`
   so the session is not bricked.

### How Gate responds to claim changes and outages

| Renewal outcome | What Gate does |
| --- | --- |
| Success | Replaces stored claims with the fresh snapshot and advances `valid_until` (never past `maxAge`). Waiting requests immediately re-evaluate `allow`; revoked group membership yields `403`. |
| Permanent rejection (`invalid_grant`, bad ID token, `sub` mismatch) | Deletes the session and refresh grant. Waiting requests see a missing session (`302` login or `401`). |
| Transient failure (timeout, 5xx, 408, 429, network error) | Sets a **3-second** backoff before retrying. If `now < valid_until`, the session continues serving the previous identity; if `now >= valid_until`, requests fail closed with `503` until renewal succeeds. |

## Logout

Gate provides local session logout at `/_gate/oidc/logout`:

- `GET /_gate/oidc/logout` returns an HTML confirmation form embedding a
  per-session CSRF token with a strict Content-Security-Policy
  (`default-src 'none'; form-action 'self'; frame-ancestors 'none'`). It reads
  the local session directly so logout still works during an IdP outage.
- `POST /_gate/oidc/logout` verifies `Origin == host.publicOrigin`, caps the
  body at 1,024 bytes, validates the CSRF token, deletes both the session and
  encrypted grant from `sessions.redb`, and returns `204 No Content` clearing
  `__Host-gate-session` (`Max-Age=0`).

:::note[Local logout only]
Gate does not implement OIDC RP-Initiated Logout or back-channel logout/token
revocation. Ending a session in Gate clears Gate's local session only; ending a
session at the identity provider takes effect in Gate only when the session
renews or expires.
:::

## See also

- [Sessions reference](/gate/reference/oidc/providers/session/)
- [Identity and session storage internals](/gate/internals/identity-storage/)
- [Secrets and persistent state](/gate/operations/secrets-and-state/)
