---
title: Architecture
description: System boundaries, responsibilities of Pingora vs. Gate, and the module structure across Nix, gate-codegen, and the Rust runtime.
---

Gate is split into three compilation and execution layers: a NixOS module
frontend that validates and renders a static Rust site model, a build-time
routing compiler (`gate-codegen`) invoked by `build.rs`, and a Linux runtime
built on Cloudflare Pingora `0.9.1`.

```text wrap=false
┌─────────────────────────────────────────────────────────────────────────┐
│ Nix evaluation (nix/)                                                   │
│  modules/* → assertions + claims.nix + routes.nix + timeouts.nix        │
│            → render.nix + rust.nix → gate-site.rs (pub static SITE)     │
└──────────────────────────────────┬──────────────────────────────────────┘
                                   │ postPatch: cp gate-site.rs src/site.rs
┌──────────────────────────────────▼──────────────────────────────────────┐
│ Cargo build (build.rs + gate-codegen/)                                  │
│  Reads src/model.rs + src/site.rs → compile_host() per virtual host     │
│  Emits $OUT_DIR/selectors.rs (plain DFA or TDFA, native/table/mixed)    │
└──────────────────────────────────┬──────────────────────────────────────┘
                                   │ include!() in src/routing.rs
┌──────────────────────────────────▼──────────────────────────────────────┐
│ Runtime binary (src/)                                                   │
│  Pingora 0.9.1 Server + Ingress service                                 │
│   ├─ TCP/TLS listeners (Pingora + rustls aws-lc-rs + plain::Redirect)   │
│   ├─ HTTP/3 listeners (quinn + h3 → custom::server::Session → Pingora)  │
│   ├─ Device supervisors (SO_BINDTODEVICE + 1s if_nametoindex poll)      │
│   ├─ ProxyHttp Gateway (routing, checks, auth, static files, proxy)     │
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
- **`gate-codegen/`**: Build-time route compiler crate (`automaton.rs`,
  `plan.rs`, `emit.rs`, `template.rs`, and the TDFA compiler/verifier under
  `tagged/`).
- **`build.rs`**: Includes `src/model.rs`, `src/site.rs`, and `src/fixture.rs`
  directly and invokes `gate-codegen` to emit `$OUT_DIR/selectors.rs` and
  `$OUT_DIR/fixture_selectors.rs`.
- **`src/`**:
  - `main.rs`, `model.rs`, `site.rs`, `fixture.rs`: CLI entry, static site
    types, generated site data, and test fixture.
  - `ingress.rs`, `device.rs`, `plain.rs`, `ready.rs`, `tls.rs`: listeners,
    device supervision, TLS, control socket, and readiness.
  - `quic.rs`, `quic/session.rs`, `quic/transport.rs`: HTTP/3 frontend.
  - `proxy.rs`, `proxy/request.rs`, `routes.rs`, `routing.rs`,
    `routing/path.rs`, `routing/captures.rs`: `ProxyHttp` implementation,
    static files, signed links, forward auth, and routing runtime.
  - `auth.rs`, `auth/{claims,exchange,grant,refresh,session,store}.rs`: native
    OIDC client, claim extraction, encrypted refresh grants, and `redb` store.

## See also

- [Nix-to-Rust compilation](/gate/internals/compilation/)
- [Concurrency model](/gate/internals/concurrency/)
- [Route selection](/gate/internals/routing-compiler/route-selection/)
