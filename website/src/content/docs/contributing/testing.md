---
title: Testing
description: Running Cargo unit and TDFA verification tests, Nix static checks, KVM NixOS VM integration tests, and understanding Gate CI.
---

For Rust changes, start with the Cargo workspace tests. Use the Nix checks to
validate generated sites, documentation, and the
[Lean 4 formal verification suite](/gate/internals/verification/), and run the
KVM NixOS VM tests to exercise live services and network traffic.

## 1. Cargo workspace tests

```bash
cargo test --locked --workspace
```

The workspace test suite is also executed automatically inside `nix/package.nix`
(`cargoTestExtraArgs = "--workspace"`) on every NixOS package build. Key suites
include:

- **`gate-codegen/src/tests.rs`:** compiles generated native, mixed, and table
  selectors via `rustc` and compares them against a linear reference oracle;
  includes 400 randomized pruning-equivalence runs, 4,096-route scaling, and
  compile-error diagnostics.
- **`gate-codegen/src/tagged/tests.rs`:** checks 27 regex patterns against
  `regex::Regex` and the all-length `verify::check` verifier, tests $94^2$
  overlapping byte-class captures, exhaustive $16^3$ 3-step transfer
  compositions across `/` and `/ap/` handoffs, 4 injected-fault negative
  controls (`witness()`), and budget fail-closed behavior.
- **`src/routing.rs`, `src/routing/path.rs` & `src/routing/captures.rs`:** tests
  path canonicalization, capture-span and group-slot bounds guards, and runs
  `configured_routing_tables_compile` on every configured host (and on
  `src/fixture.rs` in the default package) against linear reference selection
  and `regex::Regex::captures`.

## 2. Flake checks (`nix flake check`)

Run the entire check suite (requires KVM for VM tests):

```bash
nix flake check -L --no-update-lock-file --no-write-lock-file
```

Or run an individual check with `nix build .#checks.<system>.<name>`:

| Check | Type | What it verifies |
| --- | --- | --- |
| `fmt` | Static | `cargo fmt` via Crane |
| `clippy` | Static | `cargo clippy --workspace --all-targets -- -D clippy::all` |
| `gate` | Build + unit | Default package build and workspace tests |
| `options` | Static | Diffs `docs/options.md` against generated options and checks `docs/README.md` links |
| `docs` | Static | Builds the Starlight website and runs `website/scripts/check.ts` |
| `examples` | Eval | Evaluates `examples/{localhost,https,tailscale}.nix` and `example-proxy.nix` into `gateSource` |
| `claims-example` | Eval | Evaluates `tests/claims-example.nix` into `gateSource` |
| `render` | Eval | Checks option paths, invalid configurations, systemd hardening, Rust literal escaping and provider references |
| `policy` | Build | Compares generated native Rust and indexed instructions with reference evaluators |
| `spec` | Lean | Checks the decision specification, replays the proofs and audits their axioms |
| `policy-proof` | Lean + Rust | Compares generated modules with the Lean reference and tests rejection of altered output |
| `assets` | Build | Compares plain and symlinked web trees, compression, alias names and single-file mounts |
| `build-failure` | Build | Checks diagnostics for invalid patterns, asset links, direct roots and fallbacks |
| `service` | KVM VM | End-to-end HTTP/1.1, HTTP/2, HTTP/3, WebSockets, metrics, precompressed files, signed links, redirects, timeouts, reloads, concurrent socket activation and recovery after idle exit |
| `login` | KVM VM | Native OIDC login, typed claims, session renewal, shared callbacks, and logout |
| `kanidm` | KVM VM | Native OIDC integration against a real Kanidm server |
| `keycloak` | KVM VM | Native OIDC integration against a real Keycloak server |
| `tailscale` | KVM VM | Device-bound Tailscale transport and certificate renewal unit |
| `http01` | KVM VM | Pebble issuance for a host and alias on port 80, challenge paths and HTTPS redirects |
| `dns01` | KVM VM | ACME DNS-01 certificate issuance and hot reload |

## 3. Continuous integration (`.github/workflows/`)

- **`ci.yml` ("Gate CI"):** runs on pushes to `main`, tag pushes, and pull
  requests on `ubuntu-24.04` with KVM enabled (`max-jobs = 2`, `cores = 2`,
  90-minute timeout). It ignores documentation-only changes matching
  `["**/*.md", "website/**", ".github/workflows/manual.yml"]`.
  - Caches **only** Crane's Rust dependency closure (`gate.cargoArtifacts`) via
    `nix-store --export`/`--import`; Gate binaries, VM tests, and benchmarks
    always run fresh.
  - Executes `nix flake check` followed by `bash tests/benchmark.sh`.
- **`manual.yml` ("Gate manual")** checks the option reference, examples and
  rendered site. Pull requests affecting the manual get a downloadable
  preview. Pushes to `main` automatically [publish the checked site](/gate/contributing/release-process/#documentation-site-deployment).
- **`badge.yml`:** updates `status.json` on the `ci-badge` branch after
  conclusive `main` CI runs.

## See also

- [Development environment](/gate/contributing/development-environment/)
- [Benchmarking](/gate/contributing/benchmarking/)
- [Release process](/gate/contributing/release-process/)
