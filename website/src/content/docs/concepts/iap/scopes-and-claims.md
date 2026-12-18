---
title: Scopes and claims
description: How Gate requests OIDC scopes, extracts typed claims from ID tokens and UserInfo, handles missing or malformed values, and limits upstream delivery.
---

Identity providers vary widely in which scopes they require, where they place
group or attribute claims, and what JSON types they emit. Gate makes these
choices explicit in `services.gate.oidc.providers.<name>` instead of guessing
from claim names.

## Requesting scopes

`oidc.providers.<name>.scopes` controls the exact OAuth scopes Gate requests
during authorization:

- `"openid"` is required (enforced by Nix).
- Gate **never** infers scopes from declared claim names. If a claim requires
  the `groups` or `email` scope, you must list that scope in `scopes`.
- Gate does **not** automatically add `offline_access`. If your provider
  requires `offline_access` to issue a refresh token, add it explicitly to
  `scopes`.

### The `claims` authorization parameter (`claimsRequest`)

Some providers only emit optional claims when explicitly requested via the OIDC
Core `claims` parameter. Nix builds a JSON object listing every declared claim
grouped by `id_token` and `userinfo` (with `null` values):

- `"auto"` (default): Gate sends the `claims` parameter only if discovery
  advertises `claims_parameter_supported: true`.
- `"always"`: Gate always sends the `claims` parameter.
- `"never"`: Gate omits the `claims` parameter.

## Where claims come from

Each declared claim under `oidc.providers.<name>.claims.<claimName>` specifies
its `source`:

| `source` | How Gate retrieves it |
| --- | --- |
| `"idToken"` | Decoded directly from the already-verified ID token JWT payload. No extra network request is made. |
| `"userInfo"` | Fetched via `GET` to the provider's `userinfo_endpoint` with `Authorization: Bearer <access_token>` and `Accept: application/json`. |

Gate only decodes the ID token payload if at least one eligible claim uses
`"idToken"`, and only calls the UserInfo endpoint if at least one eligible claim
uses `"userInfo"`.

When calling UserInfo, Gate requires:
- A non-empty `Bearer` access token.
- HTTP `200` with `Content-Type: application/json` and a JSON object body of at
  most **256 KiB**.
- Exact subject match: `userinfo.sub` must equal the verified ID token's `sub`.
  A mismatched `sub` or malformed JSON rejects the entire login or refresh.

The shorthand option `groupsClaim` is equivalent to declaring that claim with
`source = "idToken"`, `type = "stringList"`, and `requiresScopes = []`.

## Scope grant enforcement

A claim may list `requiresScopes` (every listed scope must also appear in
`provider.scopes`). At runtime, Gate enforces RFC 6749 §§5.1 and 6:

- If the token response omits `scope`, Gate treats the requested scopes (at
  login) or the original login grant (at refresh) as granted.
- If the token response includes `scope`, Gate checks **both** the original
  login grant and the latest reported grant, so a token refresh can never
  broaden a narrowed grant.
- If any scope in `requiresScopes` was not granted, that claim slot is left
  empty—the login itself still succeeds, and any policy rule requiring that
  claim evaluates to `false`.

## Typed claim extraction

Gate reads **literal top-level JSON keys only**. Nested object paths (such as
`realm_access.roles`) and delimiter-separated strings are not parsed or split.

| `type` | Accepted JSON value | Stored representation |
| --- | --- | --- |
| `"string"` | JSON string | 1-element string list |
| `"stringList"` | JSON array of strings (at most **4,096** elements) | String list |

### Handling missing or malformed claims

Gate never coerces types and never fails a login solely because an optional
claim is absent. A claim slot becomes **empty (`[]`)** if:

- The key is absent from the ID token or UserInfo JSON.
- The JSON value has the wrong type (for example, a string where `stringList` is
  declared, a number, a boolean, or an array containing a non-string).
- A `stringList` exceeds 4,096 items.
- A scope listed in `requiresScopes` was not granted.

Extraction issues are logged at `debug` level. Because Gate's authorization
expressions are monotone, an empty slot always evaluates to `false` for any
predicate testing that claim.

## Refreshing claims

On every successful session refresh, Gate re-runs claim extraction against the
fresh ID token (and UserInfo endpoint, if configured) and completely replaces
the session's stored claim snapshot. Waiters immediately re-evaluate their route
predicates against the updated claims.

## Upstream delivery boundaries

Extracted claims are stored in `sessions.redb` and evaluated locally inside
Gate. They are **not** forwarded to backend applications as HTTP headers. When
`passIdentity = true`, Gate forwards only `X-Gate-Issuer` and `X-Gate-Subject`.

## See also

- [Claims reference](/gate/reference/oidc/providers/claims/)
- [Authorization expressions](/gate/concepts/iap/authorization-expressions/)
- [Sessions and renewal](/gate/concepts/iap/sessions/)
