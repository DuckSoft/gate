---
title: Concurrency model
description: Worker pools, Tokio runtime sharing, background OS threads, blocking pool usage, upstream FD budgeting, and synchronization primitives in Gate.
---

Gate runs inside a single Pingora `Server` process that shares one Tokio
runtime across all TCP listeners, HTTP/3 endpoints, and device supervisors,
complemented by four small dedicated OS threads for low-frequency housekeeping.

## Pingora worker pool and Tokio runtime (`src/main.rs`, `src/ingress.rs`)

- **Worker threads:** `ServerConf::threads` is set to
  `available_parallelism().min(16)`.
- **Single `Ingress` service:** Gate registers one `ingress::Ingress` service
  with Pingora (`src/ingress.rs`), so all unscoped TCP `listening::Service`
  tasks, QUIC `endpoints.accept` loops, and per-device `device::supervise`
  tasks execute inside a `tokio::task::JoinSet` on the same Pingora-managed
  Tokio runtime.
- **HTTP/3 proxy connector sizing:** each HTTP/3-enabled listener constructs an
  `Arc<HttpProxy<Gateway>>` with `threads: 1`. This sizes Pingora's internal
  connector pool without spawning additional worker threads; HTTP/3 streams run
  as Tokio tasks on the ingress runtime.

### Upstream keep-alive FD budget

At startup (`src/ingress.rs`), Gate queries `getrlimit(RLIMIT_NOFILE)`, caps
the total upstream idle connection budget at `(fd_limit / 4).min(256)`, and
divides it evenly across all TCP and HTTP/3 connectors (at least `1` idle slot
per connector).

## Dedicated background OS threads

Four subsystems run on small OS threads outside the async executor:

| Thread | Source | Purpose |
| --- | --- | --- |
| Readiness notifier | `src/ready.rs` | Short-lived thread polling `/proc/self/fd`, `/proc/self/net/tcp{,6}`, and `device::STATES` every `100ms` until `READY=1` or `25s` timeout, then exits. |
| Control socket server | `src/tls.rs` | Blocking `UnixListener::incoming()` loop on `$RUNTIME_DIRECTORY/control.sock` handling `status` (`b'S'`) and `reload-certificates` (`b'R'`). |
| Certificate refresher | `src/tls.rs` | Sleeps `60s` between calls to `Certificates::refresh()`. |
| Session flusher (`gate-session-flush`) | `src/auth/store.rs` | Wakes every `5s` to flush batched `touches` into `sessions.redb`, and every `300s` to prune expired logins, sessions, and grants. |

## Async tasks and blocking pool

- **QUIC tasks (`src/quic.rs`):** each QUIC endpoint maintains a `JoinSet` of
  connection tasks (`accept_endpoint`), and each connection maintains a
  `JoinSet` of per-stream request tasks (`serve`).
- **Blocking I/O (`tokio::task::spawn_blocking`):**
  - Runtime file `openat2(2)` and `metadata()` calls (`src/routes.rs`).
  - All `redb` read and write transactions (`Auth::storage`, `src/auth.rs`).

## Shared state and synchronization primitives

Gate avoids global lock contention on the hot request path and uses standard
Rust/Tokio synchronization primitives (no `ArcSwap` is used):

| State | Container / Lock | Contention profile |
| --- | --- | --- |
| `SITE` & compiled `SELECTORS` | Immutable `'static` data | Lock-free reads on every request. |
| `proxy::Balancer` | `Single` or `AtomicUsize` (`Relaxed`) | Lock-free round-robin across upstream endpoints. |
| `tls::Certificates` | `RwLock<HashMap<Text, Arc<Pair>>>` + `Mutex<()>` `refresh_lock` | Read-locked briefly on TLS SNI handshake; write-locked only when applying refreshed cert pairs. |
| `routes::Rules` | `Arc<Rules>` with per-root `tokio::sync::OnceCell<Arc<File>>` | Runtime directories open once per root on first use. Store manifests load once per asset set at startup. |
| `device::STATES` | `Mutex<BTreeMap<(Text, Text), State>>` | Accessed only on device state changes, readiness polls, and `gate status`. |
| `auth::Auth` discovery | Per-provider `tokio::sync::Mutex<Option<Discovery>>` | Serializes concurrent discovery/JWKS fetches under a 10s deadline. |
| `auth::refresh::Flights` | `Mutex<HashMap<String, watch::Receiver<()>>>` | Deduplicates concurrent refreshes for the same session; never held across network or DB I/O. |
| `auth::store::touches` | `RwLock<HashMap<String, i64>>` | Buffers last-seen timestamps (capped at 256 entries) to avoid per-request `redb` write transactions. |
| `quic::transport::StreamState` | `Mutex<Option<Stopped>>` + `AtomicUsize` (`resets`) | Paired 1:1 with `h3.accept()` to pass stream cancellation handles and count local resets. |

## See also

- [Listener lifecycle](/gate/internals/listener-lifecycle/)
- [HTTP/3 implementation](/gate/internals/http3/)
- [Identity and session storage](/gate/internals/identity-storage/)
