---
title: OIDC clients and providers
description: How Gate implements standardized OpenID Connect discovery, PKCE login, client authentication, and ID token verification, and where provider-specific behavior lives.
---

:::caution[Experimental feature]
Native OIDC support is **highly experimental**. Verify discovery metadata,
signing algorithms, scopes, and claim shapes against your identity provider in
a test environment before production use.
:::

Gate's native OIDC runtime implements **standardized OpenID Connect Core 1.0 and
OAuth 2.0** using the `openidconnect` crate. There are no provider-specific code
paths in Rust—differences between identity providers (such as Keycloak, Kanidm,
Authentik, or Dex) are expressed strictly through Nix configuration under
`services.gate.oidc.providers.<name>`.

## Standardized OIDC vs. provider-specific behavior

| Concern | Handled by | Details |
| --- | --- | --- |
| Discovery & JWKS | Standard OIDC runtime | Fetches `/.well-known/openid-configuration` and JWKS over HTTPS |
| Authorization Code + PKCE | Standard OIDC runtime | Always uses S256 PKCE, `state`, `nonce`, and browser-binding cookie |
| Client authentication | Standard OIDC runtime | HTTP Basic authentication (`client_secret_basic`) |
| ID token validation | Standard OIDC runtime | Verifies signature (`RS256` or `ES256`), `iss`, `aud`, `exp`, `nonce`, `azp` |
| Scope names (`groups`, `profile`, `offline_access`, etc.) | Provider-specific Nix config | Declared in `scopes` |
| Where group or role claims live (ID token vs. UserInfo) | Provider-specific Nix config | Declared in `groupsClaim` and `claims.<name>.source` |
| Claim value shape (string vs. array of strings) | Provider-specific Nix config | Declared in `claims.<name>.type` |
| Signing algorithm (`RS256` vs. `ES256`) | Provider-specific Nix config | Declared in `signingAlgorithm` |

For example, Kanidm commonly signs ID tokens with `ES256` and emits custom group
claims as an array in the ID token, whereas Keycloak commonly uses `RS256` and
can expose group membership through a protocol mapper on either the ID token or
the UserInfo endpoint. Gate handles both through the same runtime without
special cases.

## Discovery and caching

Gate never contacts your identity provider at Nix build time. At runtime, it
fetches OIDC discovery metadata lazily on the first login or renewal:

- **Serialization and deadline:** concurrent discovery requests for the same
  provider share a per-provider mutex under a single **10-second** deadline.
- **Caching:** successful discovery metadata and JWKS are cached for **300
  seconds**. Failed discovery attempts are negative-cached for **3 seconds** to
  prevent thundering herds during an issuer outage.
- **HTTPS enforcement:** `issuer`, `authorization_endpoint`, `token_endpoint`,
  and (when any claim uses `source = "userInfo"`) `userinfo_endpoint` must all
  use `https://`. Redirects are disabled on all issuer HTTP calls.

## Login flow and security bindings

When a browser starts sign-in (via a protected route redirect or
`GET /_gate/oidc/start`), Gate:

1. Generates a 32-byte random browser token and sets the host-only cookie
   `__Host-gate-browser` (`Path=/; Secure; HttpOnly; SameSite=Lax; Max-Age=300`)
   (reusing an existing valid browser token if already present).
2. Generates a random `state`, `nonce`, and **S256 PKCE** verifier/challenge.
3. Stores the pending login record in `sessions.redb` (`logins_v1`) keyed by
   `SHA-256(state)`, bound to `SHA-256(browser_token)` and the validated local
   return path (`target`), with a **300-second** TTL (capped at 4,096 pending
   logins).
4. Redirects the browser (`302`) to the provider's `authorization_endpoint` with
   `redirect_uri` set to either `https://<host>/_gate/oidc/callback` or the
   configured `sharedCallback`.

On callback, Gate requires the matching `__Host-gate-browser` cookie and
consumes the single-use `state` (or `ticket` for shared callbacks) atomically
before exchanging the authorization code at `token_endpoint`.

## Client authentication and secrets

Each provider's `clientSecretFile` must point to a runtime file outside the Nix
store. NixOS wires it via systemd `LoadCredential=oidc-<name>:<path>`.

Gate authenticates to the token endpoint using **HTTP Basic authentication**
(`client_secret_basic`). Other client authentication methods (`client_secret_post`,
`private_key_jwt`, or public clients without a secret) are not currently
supported.

## ID token verification and response limits

Gate requires a signed ID token on both initial login and session refresh, and
enforces:

- **Single JWS algorithm:** only the configured `signingAlgorithm` (`RS256`
  default, or `ES256`) is accepted.
- **Standard claims:** signature against cached JWKS, exact `iss` and `aud`,
  non-expired `exp`, matching `nonce`, and—if `azp` is present—`azp == clientId`.
- **Streaming size caps:** all issuer HTTP responses (discovery, JWKS, token
  endpoint) are capped at **1 MiB** without trusting `Content-Length`. Decoded
  ID token payloads and UserInfo response bodies are capped at **256 KiB**.
- **Strict token envelope:** token responses must include `id_token` and must
  not contain `"scope": null`.

## Current limitations

- Only confidential clients using `client_secret_basic` are supported.
- Only `RS256` and `ES256` ID token signatures are supported (one per provider).
- Encrypted ID tokens (JWE) are not supported.
- All issuer HTTP requests have a fixed 10-second timeout.
- One native OIDC provider per virtual host.

## See also

- [OIDC providers reference](/gate/reference/oidc/providers/)
- [Scopes and claims](/gate/concepts/iap/scopes-and-claims/)
- [Sessions and renewal](/gate/concepts/iap/sessions/)
