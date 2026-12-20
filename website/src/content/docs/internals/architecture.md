---
title: Architecture
description: System boundaries, responsibilities of Pingora vs. Gate, and the module structure across Nix, gate-codegen, and the Rust runtime.
---

Gate is split into three compilation and execution layers: a NixOS module
frontend that validates and renders a static Rust site model, a build-time
routing and policy compiler (`gate-codegen`) invoked by `build.rs`, and a Linux runtime
built on Cloudflare Pingora `0.9.1`.

```text wrap=false
┌─────────────────────────────────────────────────────────────────────────┐
│ Nix evaluation (nix/)                                                   │
│  modules/* → assertions + claims.nix + routes.nix + timeouts.nix        │
│            → render.nix + rust.nix → gate-site.rs (SITE, POLICY_INPUTS) │
└──────────────────────────────────┬──────────────────────────────────────┘
                                   │ postPatch: cp gate-site.rs src/site.rs
┌──────────────────────────────────▼──────────────────────────────────────┐
│ Cargo build (build.rs + gate-codegen/)                                  │
│  Reads src/model.rs + src/site.rs → compile_host() per virtual host     │
│  Emits $OUT_DIR/selectors.rs (plain DFA or TDFA, native/table/mixed)    │
│  Emits $OUT_DIR/policies.rs (native OIDC policy dispatch)               │
└──────────────────────────────────┬──────────────────────────────────────┘
                                   │ include!() in routing.rs and policy.rs
┌──────────────────────────────────▼──────────────────────────────────────┐
│ Runtime binary (src/)                                                   │
│  Pingora 0.9.1 Server + Ingress service                                 │
│   ├─ TCP/TLS listeners (Pingora + rustls aws-lc-rs + plain::Redirect)   │
│   ├─ HTTP/3 listeners (quinn + h3 → custom::server::Session → Pingora)  │
│   ├─ Device supervisors (SO_BINDTODEVICE + 1s if_nametoindex poll)      │
│   ├─ ProxyHttp Gateway (routing, auth, files, metrics, proxy)           │
│   └─ Local state (redb sessions, control.sock, 60s cert refresh)        │
└─────────────────────────────────────────────────────────────────────────┘
```

## Division of responsibilities: Pingora vs. Gate

| Responsibility | Owner | Notes |
| --- | --- | --- |
| Worker thread pool, Tokio runtime, graceful shutdown (`5s` + `30s`) | Pingora | Configured via `ServerConf` in `src/main.rs`. |
| TCP accept, HTTP/1.1 & HTTP/2 framing, response compression, upstream connection pooling & keep-alive | Pingora | `listening::Service`, `HttpProxy`, `ResponseCompressionBuilder`. |
| TLS handshake mechanics (TCP) | Pingora + `rustls` | Gate supplies `tls::Resolver` (SNI) and `tls::Handshake` callback. |
| Plain HTTP on TLS port detection (`redirectPlainHTTP`) | Gate (`src/plain.rs`) | Installed via Pingora's `PreTlsProcess` hook (`set_pre_tls_callback`). |
| HTTP/3 / QUIC transport & framing | Gate (`src/quic*`) | Uses `quinn` + `h3` and bridges into Pingora via `custom::server::Session`. |
| Device-bound listeners (`SO_BINDTODEVICE`) & interface recovery | Gate (`src/device.rs`) | Hands sockets to per-device Pingora `listening::Service` via a private `Fds` table. |
| Systemd readiness (`sd_notify`) | Gate (`src/ready.rs`) | Inspects `/proc/self/fd`, `/proc/self/net/tcp{,6}`, and `device::STATES`. |
| Host binding, path canonicalization, route selection & captures | Gate (`src/routing*`, `gate-codegen/`) | Compiled DFA / TDFA selectors with zero runtime fallback. |
| Request policy checks, signed links, store manifests, runtime files (`openat2`), metrics, forward auth, native OIDC & `redb` sessions | Gate (`src/proxy*`, `src/routes.rs`, `src/auth*`) | Runs inside Pingora's `ProxyHttp::request_filter` and `request_body_filter`. |
| Upstream peer selection, DNS lookup, connect retries, header/cookie filtering | Gate (`src/proxy.rs`) | Runs inside `upstream_peer`, `fail_to_connect`, `upstream_request_filter`, `upstream_response_filter`. |

## Source layout

- **`nix/`**: NixOS module definitions (`nix/modules/*/default.nix`), lowering helpers
  (`routes.nix`, `claims.nix`, `timeouts.nix`, `render.nix`, `rust.nix`),
  the [immutable asset builder](/gate/reference/virtual-hosts/actions/#serving-files)
  (`assets/default.nix`, `assets/prepare.py`),
  Tailscale cert units (`tailscale-certs.nix`), Crane packaging
  (`package.nix`), and documentation generators (`options.nix`, `manual.nix`).
- **`gate-codegen/`**: the build-only route and policy compiler—unified regex
  IR (`regex_ir.rs`, `hir.rs`) and `$`-template parser (`interpolate.rs`),
  plain DFA and TDFA compilers with compile-time slice validators (`tagged/`),
  and the single-pass native OIDC policy compiler (`policy/`).
- **`build.rs`**: validates site index tables and invokes both compilers for the
  configured site and test fixture, emitting `selectors.rs` and `policies.rs`.
- **`verification/`**: the [Lean 4 specification, TDFA theory, compiler
  contracts, and 7-layer Aeneas proof suite](/gate/internals/verification/).
- **`src/`**:
  - `policy.rs` connects generated predicates to session data; `metrics.rs`
    and `metrics/` record and serve configured Prometheus views.
  - `main.rs`, `model.rs`, `site.rs`, `fixture.rs`: CLI entry, static site
    types, generated site data, and test fixture.
  - `ingress.rs`, `device.rs`, `plain.rs`, `ready.rs`, `tls.rs`: listeners,
    device supervision, TLS, control socket, and readiness.
  - `quic.rs`, `quic/session.rs`, `quic/transport.rs`: HTTP/3 frontend.
  - `proxy.rs`, `proxy/request.rs`, `routes.rs`, `routing.rs`,
    `routing/{path,bounds,captures}.rs`: `ProxyHttp` implementation, static
    files, signed links, forward auth, path canonicalization, and routing runtime.
  - `auth.rs`, `auth/{claims,exchange,grant,refresh,session,store}.rs`: native
    OIDC client, claim extraction, encrypted refresh grants, and `redb` store.

## See also

- [Nix-to-Rust compilation](/gate/internals/compilation/)
- [Concurrency model](/gate/internals/concurrency/)
- [Route selection](/gate/internals/routing-compiler/route-selection/)
