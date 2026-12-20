---
title: Security considerations
description: Trust boundaries, header sanitization, CSRF defenses, filesystem containment, and known security limitations of Gate.
---

Gate is designed to enforce strict defaults at the reverse-proxy boundary so
misconfigured upstreams or hostile clients cannot easily spoof identity, escape
static file roots, or bypass TLS.

## Process isolation

`gate.service` runs as a dedicated unprivileged `gate:gate` user with
`NoNewPrivileges=true`, `ProtectSystem=strict`, `ProtectHome=true`,
`PrivateTmp=true`, and `UMask=0077`. `CAP_NET_BIND_SERVICE` is granted only when
at least one listener binds a port below 1024; otherwise Gate runs with an empty
capability set.

## Header and cookie sanitization

Before proxying any request to an upstream backend, Gate:

- Strips all incoming `X-Forwarded-*`, `X-Auth-Request-*`, `X-Gate-*`,
  `Forwarded`, `X-Real-Ip`, `X-User`, `X-Email`, `Proxy-Authorization`,
  `Proxy-Connection`, `Connection`, `Keep-Alive`, and `Upgrade` headers.
- Rejects requests (`400`) whose `Connection` header tries to nominate `host`,
  `content-length`, or `transfer-encoding`.
- Strips `__Host-gate-*` cookies from incoming `Cookie` headers and drops any
  upstream `Set-Cookie` starting with `__Host-gate-*`.
- Strips `Authorization` on protected routes unless `passAuthorization = true`.

When `passIdentity = true` is enabled, upstreams can trust `X-Gate-Issuer` and
`X-Gate-Subject` **only** if they are not directly reachable bypassing Gate
(for example, bound to `127.0.0.1`, a Unix socket, or a firewalled private
interface).

## CSRF and browser origin protections

- **Native OIDC implicit guard:** on native OIDC routes with
  `originPolicy = "default"`, Gate requires `Origin == host.publicOrigin` on
  WebSocket upgrades and on all methods other than `GET`, `HEAD`, and `OPTIONS`.
- **Explicit route controls:** any route can enforce `originPolicy =
  "same-origin"` or `"same-origin-or-absent"`, `rejectCrossSite = true`
  (rejecting `Sec-Fetch-Site: cross-site`), `clientNetworks` (IP/CIDR
  allowlist), and `strictCookies = true` (rewriting upstream `Set-Cookie`
  headers to `Secure; HttpOnly; SameSite=Strict`).
- **Logout protection:** `POST /_gate/oidc/logout` enforces `Origin ==
  host.publicOrigin`, a 1,024-byte body limit, and a per-session CSRF token.

## Static file containment

For [preprocessed Nix store inputs](/gate/reference/virtual-hosts/actions/#serving-files),
Nix materializes files and directories reached through symlinks in the
source output's dependency closure. Review the entire tree you publish,
including linked directories. Broken links, cycles, links outside the
closure and special files fail the build. Gate looks up the requested
name in the embedded manifest and opens only the selected entry.
Access policies apply to HTTP requests. Anyone with access to the Nix
store can read the files there.

For direct reads (`preprocess = false`), including runtime directories
such as `/srv/downloads`, Gate resolves files using
Linux's `openat2(2)` system call with `RESOLVE_BENEATH | RESOLVE_NO_MAGICLINKS |
O_NONBLOCK | O_CLOEXEC`. Symlinks escaping `root`, `..` traversals, `/proc`
magic links, directories, FIFOs, and device nodes are rejected (`404`).

:::caution[Kernel requirement]
`openat2` requires Linux 5.6 or newer. If a kernel does not support `openat2`,
Gate logs a one-time warning and runtime file opens fail.
:::

## TLS and OIDC hardening

- **SNI/Host alignment:** HTTPS requests whose `Host`/`:authority` does not
  match TLS SNI are rejected with `421 Misdirected Request`.
- **Strict certificate validity:** Gate validates chains, SANs, and key pairing
  at load time, and refuses to serve expired certificates at handshake time.
- **OIDC safeguards:** HTTPS-only endpoints, redirects disabled, streaming size
  caps (1 MiB HTTP responses, 256 KiB ID token payload and UserInfo body),
  single configured JWS algorithm (`RS256` or `ES256`), PKCE S256, browser
  cookie binding (`__Host-gate-browser`), and `sub` matching on UserInfo.

## Formal verification guarantees

Gate's decision core—RFC path canonicalization (`path::canon_bytes`), TDFA
route selection and capture bounds, algebraic OIDC policy resolution/emission
and short-circuit claim evaluation (`Snapshot`), and runtime slice-bounds
guards (`bounds::*`)—is extracted from production Rust via Aeneas and verified
in Lean 4. This rules out path-normalization desyncs, routing precedence
inversions, capture out-of-bounds reads, and OIDC policy slot mix-ups by
construction.

Formal proofs do **not** replace operational hardening: `rustc`, Pingora,
`rustls`, `redb`, your OIDC identity provider, and host/network isolation
remain inside the Trusted Computing Base. See
[Formal verification](/gate/internals/verification/) for the full scope, the
remaining external glue premises, and opt-in per-site checks
(`gateWithTdfaCheck` and `gateWithPolicyCheck`).

## Known limitations and caveats

- **Local-only logout:** Gate does not perform OIDC RP-Initiated Logout or
  back-channel revocation. Revoking a user at the IdP takes effect in Gate only
  on the next session renewal or expiry.
- **Open WebSockets:** authorization is checked only on upgrade; open WebSockets
  are not closed when a session expires or claims change.
- **Signed links use MD5:** for Nginx `secure_link` compatibility, signed links
  use raw MD5 concatenation rather than HMAC-SHA256. Use high-entropy secrets
  and short expiration windows.
- **Single-node session store:** `sessions.redb` is local to one host and is
  encrypted only for refresh grants (`oidc_grants_v1`), not for stored claim
  snapshots (protected by `0700` directory permissions).

## See also

- [Authentication and authorization](/gate/concepts/iap/authentication-and-authorization/)
- [Signed links](/gate/concepts/signed-links/)
- [Secrets and persistent state](/gate/operations/secrets-and-state/)
