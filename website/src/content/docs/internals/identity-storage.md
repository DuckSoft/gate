---
title: Identity and session storage
description: redb table schema, SHA-256 token hashing, write-batched activity touches, AES-256-GCM refresh grants, and single-flight renewal in src/auth/.
---

Native OIDC state lives in `$STATE_DIRECTORY/sessions.redb` managed by `redb`
5.0 (`src/auth/store.rs`), paired with encrypted refresh grants
(`src/auth/grant.rs`) and single-flight renewal (`src/auth/refresh.rs`).

## `redb` schema (`src/auth/store.rs`)

Gate opens four tables in `sessions.redb`:

| Table | Key | Value | Purpose |
| --- | --- | --- | --- |
| `logins_v1` | `Base64Url(SHA-256(state \| ticket))` | `(site_binding, exp_ts, json(Pending))` | Pending OIDC logins and shared-callback tickets (TTL `300s`, capped at `MAX_LOGINS = 4096`; prunes expired entries when cap is reached). |
| `sessions_v2` | `Base64Url(SHA-256(sid))` | `(site_binding, hard_expires, last_seen, idle_limit, json(Session))` | Active sessions and extracted claim snapshots (`Snapshot::Groups` or `Snapshot::Claims`). |
| `oidc_grants_v1` | `Base64Url(SHA-256(sid))` | Encrypted grant bytes | Stored separately from `sessions_v2` so hot read and activity-touch paths never deserialize or touch refresh tokens. |
| `sessions_v1` | *(legacy)* | *(legacy)* | Migrated once on startup (`Store::initialize`) into `sessions_v2` with `LEGACY_IDLE = 1800s` and no refresh grant. |

### Site binding hash (`src/auth.rs`)

Every login and session record carries a `site_binding` digest computed with
SHA-256 over `(domain, host.origin, provider.issuer, provider.client,
schema_hash_or_legacy_field, scopes, signing_algorithm, callback_origin,
callback_path)`. Any mismatch treats the record as absent, cleanly invalidating
stale sessions when security-relevant settings change while preserving them
when only `allow` predicates or `claimsRequest` change.

## Write-batched activity touches (`touches`)

Writing to `redb` on every authenticated HTTP request would serialize traffic
behind write transactions. Instead, `Store` maintains an in-memory
`RwLock<HashMap<String, i64>>` (`touches`, max `MAX_TOUCHES = 256` entries):

- **Hot read (`active()`):** reads `touches` *before* opening a `redb` read
  snapshot so the latest in-memory `last_seen` is always observed, then updates
  `touches` in memory.
- **Periodic flush & prune:** the background `gate-session-flush` OS thread
  flushes `touches` every **5 seconds** (`Flush::Periodic`) and prunes expired
  logins, expired/idle sessions, and orphaned grants every **300 seconds**
  (`Flush::Prune`).
- **Back-pressure flush:** if inserting into `touches` hits `256` entries, the
  caller performs a synchronous `Flush::Pressure`.
- **Race-free commit and logout ordering:** `with_batch()` keeps the flushed
  snapshot visible in `touches` until `tx.commit()` succeeds and removes an
  entry only if its timestamp still equals the flushed value. `flush()` only
  updates rows that still exist in `sessions_v2`, so a concurrent logout
  (`remove`) always wins.

All blocking `redb` operations execute on Tokio's blocking pool via
`Auth::storage` (`spawn_blocking`).

## Encrypted refresh grants (`src/auth/grant.rs`)

Refresh tokens and renewal metadata (`Grant { token, nonce, auth_time, azp,
original_scopes }`) are sealed before writing to `oidc_grants_v1`:

1. Derive a 32-byte key via `HKDF-SHA256(salt = "gate/oidc", ikm =
   client_secret, info = "refresh-grant/v1")`.
2. Encrypt the JSON payload with **AES-256-GCM** (`aws_lc_rs::aead::RandomizedNonceKey`)
   using a fresh random 12-byte nonce (appended to ciphertext + tag) and AAD =
   `"{site_binding}:{session_key_hash}"`.

Because the AAD binds each ciphertext to both the site configuration and the
specific session key hash, grants cannot be transplanted between sessions or
hosts.

## Single-flight renewal and rotation safety (`src/auth/refresh.rs`)

When `Store::lookup` returns `Lookup::Refresh`:

1. `Auth::identity` checks `Flights` (`Mutex<HashMap<String, watch::Receiver<()>>>`).
   If a renewal is already running for that session key, the caller awaits the
   `watch` channel and then re-reads the updated session from `redb`.
2. Otherwise, Gate spawns a detached Tokio task (with a `10s` deadline) that
   outlives the initiating HTTP request and holds no `Flights` or DB lock
   across network I/O.
3. During `Auth::exchange`, Gate captures any rotated `replacement` refresh
   token **outside** the timed future. If the token endpoint succeeds and
   rotates the refresh token, but a subsequent UserInfo fetch fails or times
   out, Gate still encrypts and commits the replacement grant while keeping the
   previous identity and `valid_until`, preventing a lost refresh token from
   breaking the session.
4. On `Failure::Rejected`, Gate deletes both `sessions_v2` and `oidc_grants_v1`
   rows. On `Failure::Unavailable`, Gate sets `refresh_at = Some(now + 3)`
   (3-second backoff), serving the old identity while `now < valid_until` and
   returning `Lookup::Unavailable` (`503`) once expired.

## Discovery and claim snapshot storage (`src/auth.rs`, `src/auth/claims.rs`)

- Discovery metadata and JWKS are cached per provider for `300s` (negative
  cached for `3s`) behind a per-provider `tokio::sync::Mutex` with a `10s`
  deadline.
- Claim snapshots use `Snapshot::Groups(Vec<String>)` for backward
  compatibility when a provider has no `claims` or a single `IdToken`
  `StringList` with empty `requiresScopes`, and `Snapshot::Claims(Vec<Vec<String>>)`
  (indexed in sorted claim-name order) otherwise.

## See also

- [Sessions and renewal](/gate/concepts/iap/sessions/)
- [Scopes and claims](/gate/concepts/iap/scopes-and-claims/)
- [Secrets and persistent state](/gate/operations/secrets-and-state/)
