---
title: Troubleshooting
description: Practical diagnostic tables for HTTP error codes, startup readiness failures, TLS reloads, OIDC issues, HTTP/3, and build-time errors.
---

Start with `systemctl status gate.service` and `journalctl -u gate.service -n 100`.
If the daemon is running, [check its live status](/gate/operations/cli/) for
loaded certificates and device-bound listeners.

## HTTP status codes returned by Gate

| Status | Common causes | What to check |
| --- | --- | --- |
| `400` Bad Request | Malformed/duplicate `Host` or `:authority` mismatch, `@` in authority, invalid canonical path (`//`, `..`, `%2F`, `%25`, `\`), invalid `Upgrade` header, missing OIDC callback parameters or `__Host-gate-browser` cookie, or `Connection` nominating `host`/`content-length`/`transfer-encoding`. | Inspect the client request path and headers; for OIDC callbacks verify cookies are allowed on HTTPS and no intermediary stripped `__Host-gate-browser`. |
| `401` Unauthorized | Unauthenticated request on an API/WebSocket/non-HTML route (`Accept` lacks `text/html` for OIDC), expired/invalid OIDC callback or shared-callback handoff, or forward-auth returned `401`. | Check `gate::auth` logs; verify `unauthenticated` setting and client `Accept` header. |
| `403` Forbidden | Unsafe method on HTTP→HTTPS or alias redirect (`redirectUnsafeMethods = false`), peer IP outside `clientNetworks`, `Sec-Fetch-Site: cross-site`, `Origin` mismatch (including native OIDC implicit guard on POST/WS), invalid signed link signature, OIDC `allow` predicate returned `false`, or forward-auth returned `403` / omitted `X-Auth-Request-User`. | Enable `RUST_LOG=info,gate::auth=debug` to inspect claim extraction; verify `Origin` header matches `publicOrigin` exactly. |
| `404` Not Found | No route matched the canonical path, unknown `/_gate/*` path, or static `file` target missing / not a regular file / escapes `root`. | [Inspect the compiled routes](/gate/operations/cli/) and `excludePrefix`. Check `file.root` permissions for user `gate`. |
| `405` Method Not Allowed | Non-`GET` on a `sharedCallback` path, or non-`GET`/`HEAD` on a `file` or `metrics` route. | Verify HTTP method. |
| `410` Gone | Signed link signature is valid, but `expires` is in the past. | Check clock sync (NTP) between the minting app and Gate host, and check link TTL. |
| `413` Payload Too Large | Request `Content-Length` or streamed body exceeded `maxBodyBytes`, or `POST /_gate/oidc/logout` body exceeded 1,024 bytes. | Increase `maxBodyBytes` on the route if larger uploads are expected. |
| `416` Range Not Satisfiable | `Range` header on a `file` route is outside the file size. | Check client range request against file size. |
| `421` Misdirected Request | `Host`/`:authority` does not match TLS SNI, host is not bound to this listener, or port does not match `publicOrigin`. | Verify `virtualHosts.<name>.listeners`, `publicOrigin`, and `serverAliases`. |
| `431` Request Header Fields Too Large | Total request headers exceed 32 KiB or 100 headers. | Check for oversized cookies or proxy header loops. |
| `503` Service Unavailable | OIDC discovery/token/UserInfo timeout or issuer outage (on an expired session), `sessions.redb` I/O error, forward-auth timeout/5xx/3xx, or upstream DNS failure / zero resolved addresses. | Check `journalctl -u gate.service`, upstream DNS/health, and IdP reachability over HTTPS. |

## Startup, listener, and readiness failures

| Symptom | Cause | Resolution |
| --- | --- | --- |
| `gate.service` exits after 25s without becoming ready | A `Scope::Any` listener failed to bind or a device-bound transport with `requiredForReadiness = true` stayed in `waiting` / `retrying`. | Run `journalctl -u gate.service`; check `ss -tulpn` for port conflicts and verify the overlay interface (e.g. `tailscale0`) is up. |
| `gate status` shows `waiting` on a Tailscale/Nebula/Yggdrasil listener | The Linux TUN interface does not exist yet (`ENODEV`). | Verify the VPN service is running and creates a kernel interface matching the configured device name. Gate will bind automatically within 1s once it appears. |
| `build a configured Gate with the NixOS module` | `gate serve` was run on the unconfigured default flake package (`SITE.listeners` is empty). | Run the host-compiled binary from `config.system.build.gate` via NixOS. |

## TLS and certificate issues

| Symptom | Cause | Resolution |
| --- | --- | --- |
| TLS handshake fails for a host | Certificate not loaded, expired (`now >= valid_until`), SAN mismatch, untrusted CA, or key mismatch. | [Check the loaded hosts](/gate/operations/cli/) and check `journalctl -u gate.service` for `Certificates::refresh` warnings. |
| Permission denied reading ACME or manual certs | `gate` user lacks group read permission on the directory or `key.pem`. | Verify `tls.useACMEHost` (adds ACME group automatically) or set `tls.files.readGroup` / `services.gate.supplementaryGroups`. |
| Tailscale cert not renewing | `tailscaled` unreachable or `permitCertUid` overridden. | Check `systemctl status gate-tailscale-certs@<host>.service` and `journalctl -u 'gate-tailscale-certs@*'`. |

## OIDC and IAP issues

| Symptom | Cause | Resolution |
| --- | --- | --- |
| User signs in successfully but immediately gets `403` | Claim missing, wrong JSON type (`string` vs `stringList`), missing scope in `scopes`, or `groupsClaim` / `claims.<name>.source` points to the wrong source (`idToken` vs `userInfo`). | Set `RUST_LOG=info,gate::auth=debug`, sign in again, and check `gate::auth` logs for claim extraction diagnostics. |
| Login loop or `401` on callback | Wrong `signingAlgorithm` (`RS256` vs `ES256`), `redirect_uri` mismatch at IdP, or `azp != clientId`. | Check `gate::auth` logs and compare `oidc.providers.<name>` against the IdP client registration. |
| Group removal at IdP not taking effect immediately | Gate evaluates cached claims until the next on-demand session renewal (`valid_until - beforeExpiry`). | Wait for renewal, shorten token lifetime at the IdP, or have the user visit `/_gate/oidc/logout`. |

## Static files, socket activation and metrics

| Symptom | First check |
| --- | --- |
| A store-backed file appeared after an upgrade | Inspect the source tree for symlinks. [Preprocessing](/gate/reference/virtual-hosts/actions/#serving-files) follows links within its closure. Review any linked directories before making the site public. |
| A browser repeatedly receives `304` | Compare the ETag and `Content-Encoding` for the same request. The default public cache policy allows reuse after [revalidation](/gate/guides/static-site/#check-compression-and-caching). |
| First request to a socket-activated app times out | Check the socket and service journals. If the socket is already listening, compare startup time with `ioTimeout`. [Test a second activation](/gate/guides/socket-activation/). |
| Scrapes return `421` or `404` | Match the target host and port to the monitoring host's `publicOrigin`. Request the exact metrics path, including any trailing slash. [Verify both ends](/gate/guides/prometheus/#verify-both-ends). |

## HTTP/3 issues

| Symptom | Cause | Resolution |
| --- | --- | --- |
| Browser stays on HTTP/2 despite `http3 = true` | UDP port blocked by firewall, or client has not seen `Alt-Svc: h3=":<port>"; ma=86400` yet. | Verify `openFirewall = true` (opens UDP alongside TCP) or allow UDP manually, and confirm `Alt-Svc` appears in HTTPS response headers. |
| WebSocket fails over HTTP/3 | HTTP/3 does not support `CONNECT` or `101 Switching Protocols` in Gate. | Browsers normally negotiate WebSockets over HTTP/1.1; ensure TCP/HTTPS is reachable on the same host. |

## Build-time Nix and route compilation errors

| Error | Cause | Resolution |
| --- | --- | --- |
| `unsupported regex feature` (`\b`, `\B`) | Word-boundary assertions are unsupported by Gate's byte-class DFA. | Rewrite the pattern using explicit character classes (for example `(?:/|$)`). |
| `non-ASCII regex pattern` | Regex contains UTF-8 characters outside ASCII. | Replace non-ASCII characters with uppercase percent-encoded bytes (e.g. `%C3%A9`). |
| Native source limit (`4 MiB`) exceeded | Large host compiled as native Rust branches. | Add path subtrees (or `"/"`) to `virtualHosts.<name>.routing.tablePrefixes`. |
| State, register (`256`), or construction budget exceeded | Pattern set causes automaton or TDFA state explosion. | Simplify overlapping regexes, anchor patterns with `^`, or reduce capture groups. Note: `tablePrefixes` reduces native Rust code size, not automaton state explosion. |

## See also

- [Logging and observability](/gate/operations/logging/)
- [Command-line interface](/gate/operations/cli/)
- [Route selection internals](/gate/internals/routing-compiler/route-selection/)
