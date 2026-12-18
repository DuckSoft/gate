---
title: Benchmarking
description: Running Gate's NixOS VM HTTP/2 benchmark harness, interpreting its metrics, and comparing changes reproducibly.
---

Gate's benchmark harness (`tests/benchmark.sh`, `tests/benchmark.nix`,
`tests/benchmark.py`) runs five fixed-work HTTP/2 workloads inside a 4-vCPU
NixOS virtual machine and outputs structured JSON metrics.

## Running the benchmark

```bash
bash tests/benchmark.sh > benchmark.json
```

`tests/benchmark.sh` builds `.#benchmark-driver` (caching the VM image via Nix)
and executes `nixos-test-driver` in a fresh temporary directory with a
300-second timeout. KVM is required.

## Guest setup and workloads

The VM guest (`tests/benchmark.nix`) reuses `tests/login-node.nix` with 4 vCPUs,
`pkgs.nghttp2` (`h2load`), `RUST_LOG = "warn"`, and `kvm-clock` when available.

Each workload runs `h2load --alpn-list=h2 -c 8 -m 4 -t 2` with a **10%
warm-up** followed by **3 measured rounds**:

| Workload | Requests | Target | Purpose |
| --- | ---: | --- | --- |
| `local` | 40,000 | `https://alternate.test:9446/` (`204`, 0 B) | Local response baseline |
| `capture` | 40,000 | `https://app.test:9443/move/item` (`302`, 0 B) | Regex capture `^/move/([a-z]+)$` → `https://docs.test:8443/guide/$1` |
| `proxy` | 2,000 | `https://app.test:9443/strip/bulk` (`200`, 128 KiB) | Upstream proxying with `stripPrefix` |
| `iap` | 2,000 | `https://app.test:9443/api` (`200`, 17 B) | Native OIDC group policy |
| `claims` | 2,000 | `https://app.test:9443/finance` (`200`, 17 B) | Mixed ID token + UserInfo claim rule |

## Metrics and correctness assertions

For every workload, `tests/benchmark.py` records:

- Throughput: `req_s`
- Latency percentiles: `p50_ms`, `p95_ms`, `p99_ms`
- Gate cgroup CPU: `gate_cpu_us_per_req`, `gate_cpu_cores` (from `cpu.stat`)
- Memory: `rss_idle_mib`, `rss_after_mib`, `rss_after_idle_mib` (after 2s idle),
  and `gate_cgroup_peak_mib` (`memory.peak`)

The script hard-asserts HTTP/2 negotiation, zero failed/errored/timed-out
requests, exact HTTP status and byte totals, **zero issuer calls** during `iap`
and `claims` load, and no `gate.service` PID restart.

In CI (`.github/workflows/ci.yml`), `benchmark.sh` runs after `nix flake check`
and formats the median metrics into `$GITHUB_STEP_SUMMARY` for informational
tracking.

## Comparing changes reliably

- Run pairs of baseline and candidate builds in alternating order on an
  otherwise quiet host to reduce thermal and scheduler noise.
- Remember that client, Gate, and upstream share one 4-vCPU VM guest: compare
  `gate_cpu_us_per_req` alongside `req_s` to distinguish Gate CPU changes from
  client or backend bottlenecks.

## See also

- [Performance characteristics](/gate/internals/performance/)
- [Testing](/gate/contributing/testing/)
