---
title: Performance characteristics
description: Theoretical complexity bounds, demonstrated benchmark and qualification measurements, and known performance limitations in Gate.
---

This page separates **theoretical complexity bounds**, **demonstrated
measurements** from Gate's benchmark harness and TDFA qualification runs, and
**known limitations** that are not yet measured at production scale.

## Theoretical complexity bounds

### Route selection and capture extraction

For a canonical path of length $n$, let $m \le n$ be the number of bytes
consumed before EOF or a certified terminal shortcut, $a_j$ the number of
primitive register reads/writes on edge $j$, $k$ the number of requested output
groups, and $R$ the maximum live register bank size on the host (capped at
$256$):

- **Time:** $O\left(1 + m + \sum_{j=1}^{m} a_j + k\right)$ per selection (plus
  $O(R)$ if a backend zero-initializes the full host bank on entry). Every
  input byte is visited at most once; there is no regex backtracking.
- **Stack / heap storage:** $O(R + k)$. At $R = 256$ on 64-bit targets, the
  register bank occupies 2 KiB on the stack and is dropped before any
  asynchronous authorization `await`. Output `Spans` requires **zero heap
  allocations** for $k \in \{0, 1, 2\}$ and a single allocation for $k > 2$.
- **Trade-off on mixed hosts:** a plain host pays zero register traffic. On a
  tagged host, requests that miss or match a literal route may still execute
  register transfers while a capture-using regex remains live in $P(q)$.

### Host, callback, and session lookups

- Hostname lookup (`ListenerHosts::find`) and shared callback lookup
  (`Host::callback`): $O(\log H)$ binary search over compiled static slices.
- Native OIDC authorization: $O(1)$ local `redb` read + in-memory `touches`
  update (no network call to the IdP except on-demand renewal), plus short-circuit
  Rust evaluation of the compiled `allow`.
- Forward authentication: one live HTTP `GET` per request (no caching).

## Demonstrated measurements

### 1. Continuous NixOS VM benchmark (`tests/benchmark.*`)

Gate includes a reproducible single-guest NixOS VM benchmark
(`bash tests/benchmark.sh`) running `h2load -c 8 -m 4 -t 2` over HTTP/2 on a
4-vCPU guest with 10% warm-up and 3 measured rounds across 6 fixed-work
workloads:

| Workload | Requests | Path / Action | What it demonstrates |
| --- | ---: | --- | --- |
| `local` | 40,000 | `204` local response | Baseline HTTP/2 + TLS + routing overhead |
| `capture` | 40,000 | `302` regex capture redirect (`^/move/([a-z]+)$`) | Single-pass TDFA capture + redirect rendering |
| `proxy` | 2,000 | `200` proxied 128 KiB body with `stripPrefix` | Upstream HTTP proxying throughput and memory |
| `login` | 2,000 | `200` OIDC login only | Local session without group or claim tests |
| `iap` | 2,000 | `200` OIDC group policy | Local session + predicate evaluation with **zero** issuer calls |
| `claims` | 2,000 | `200` mixed ID token + UserInfo claim rule | Multi-claim predicate evaluation with **zero** issuer calls |

This harness measures throughput (`req_s`), latency percentiles (`p50`, `p95`,
`p99`), Gate cgroup CPU (`gate_cpu_us_per_req`, `gate_cpu_cores`), RSS before
and after load (`rss_idle_mib`, `rss_after_mib`, `rss_after_idle_mib`), and
cgroup peak memory (`gate_cgroup_peak_mib`), and runs on every CI push as an
informational summary (no hard regression threshold).

### 2. Offline TDFA qualification vs. v0.4.0 (`docs/tdfa-spec.md` §10)

The following measurements were recorded during offline qualification on
x86-64 Linux (release build: `opt-level = 3`, `lto = "thin"`,
`codegen-units = 1`), comparing single-pass TDFA selection against v0.4.0's
two-pass selector (plain DFA + second regex capture search). Full methodology
and tables appear in the [Tagged DFA specification](/gate/internals/routing-compiler/tdfa-specification/):

- **Microbenchmark (8-rule synthetic host):**
  - Two-group capture (`/api/name/1234`): dropped from `183 ns` to `52 ns`
    (native), `175 ns` to `62 ns` (mixed), and `181 ns` to `105 ns` (table).
  - Greedy split on a 4 KiB path: dropped from `~52,300 ns` to `2,675 ns`
    (native) and `~9,057–9,657 ns` (table/mixed).
  - Exact literal `/api/health` on the same capture-heavy host increased from
    `25 ns` to `39 ns` (native) due to live tracker moves before the route
    settled.
- **End-to-end HTTP/2 VM comparison (4 vCPU guests, 5,644,800 measured requests):**
  - Greedy split on a 4 KiB path improved throughput by **+17.9% to +22.8%**
    and reduced Gate cgroup CPU per request by **−22.5% to −33.6%**.
  - Two-field redirect improved by **+3.3%** RPS (**−5.2%** CPU); plain hosts
    and proxied rewrites stayed within measurement noise.
- **Build-time packed table emitter (2,048 exact paths + `^/doc/(.*)$`, 47,357 rows):**
  - Replacing tuple-array emission with a single packed byte literal reduced
    standalone `rustc -O` compile time from `45.74 s` to `2.67 s`, peak compile
    RSS from `3,399 MiB` to `317 MiB`, and probe binary size from `12.3 MB` to
    `6.4 MB`.

## Known limitations and unmeasured workloads

- **Large native matchers remain expensive to compile:** compiling 256
  unanchored rules with native branches can take minutes and ~1 GiB of `rustc`
  RAM; use `routing.tablePrefixes` to bound compile-time cost.
- **Multi-host and long-soak benchmarks not yet published:** the VM harness
  currently runs short fixed-work bursts with client, Gate, and upstream
  sharing one guest, so it does not yet measure multi-day memory stability,
  4,096-route live traffic, or HTTP/3 throughput. Dedicated multi-host and
  long-soak benchmark data will be published later.
- **Upstream keep-alive pool cap:** idle upstream connections are capped at
  `(RLIMIT_NOFILE / 4).min(256)` divided across connectors.
- **HTTP/3 connection retirement:** connections hitting 64 local stream resets
  send `GOAWAY` and drain to work around upstream `h3`/`quinn` state retention.

## See also

- [Tagged DFA specification](/gate/internals/routing-compiler/tdfa-specification/)
- [Optimizations](/gate/internals/routing-compiler/optimizations/)
- [Benchmarking](/gate/contributing/benchmarking/)
