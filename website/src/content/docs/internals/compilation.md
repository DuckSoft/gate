---
title: Nix-to-Rust compilation
description: How NixOS module declarations are validated, lowered to static Rust tables and predicates, cached with Crane, and compiled with build.rs.
---

Every Gate deployment compiles its configuration into `src/site.rs` rather than
parsing a runtime configuration file. The pipeline separates dependency
compilation from site compilation so changing a route or policy only recompiles
the `gate` crate itself.

## Stage 1: Module merging and eager validation (`nix/module.nix`)

`nix/module.nix` imports component modules from `nix/modules/` through a
`component` helper that preserves `_file` metadata for option documentation.

Every validation rule (`checks`) is wired in **two** places:

1. Standard NixOS `config.assertions`.
2. An eager guard inside `site`: if any assertion fails, evaluating
   `config.system.build.gateSource` or `config.system.build.gate` throws
   immediately.

This also catches Gate option errors when building only the generated source.
Building the full system checks additional NixOS assertions. Rust compilation
and checks on the resulting executable happen later.

## Stage 2: Safe Rust code generation (`nix/render.nix`, `nix/rust.nix`)

`nix/render.nix` produces a single derivation (`gate-site.rs`) defining
single-source-of-truth decision metadata constants (`ROUTE_POLICIES`,
`POLICY_PROVIDERS`, `PROVIDER_SCHEMAS`) referenced directly by
`pub static SITE: Site = ...;` using types from `crate::model`:

- **No user-supplied Rust identifiers:** attribute names from Nix (listeners,
  virtual hosts, upstreams, providers, policies) are never emitted as Rust
  identifiers. Instead, `render.nix` assigns dense typed indices (`HostId(i)`,
  `PoolId(i)`, `ProviderId(i)`, `PolicyId(i)`, `NetworkId(i)`) in
  `builtins.attrNames` (sorted) order matching `lib.mapAttrsToList` emission.
- **String escaping (`nix/rust.nix`):** `rust.string` rejects all ASCII control
  characters (`[^[:cntrl:]]*`), escapes `\` and `"`, and escapes Unicode
  bidirectional control codepoints (`U+202A`–`U+202E`, `U+2066`–`U+2069`) as
  `\u{...}` to prevent Trojan Source attacks in generated code.
- **Deduplication and pre-sorting:**
  - `clientNetworks` across all routes are deduplicated into `SITE.networks` and
    referenced by `NetworkId`.
  - Per-listener hostname/alias bindings (`Listener.names`) and per-host shared
    OIDC callbacks (`Host.callbacks`) are emitted in sorted order for runtime
    binary search.
  - `redirect.target` is split at render time into a fixed `origin` and a path
    template so only the path undergoes capture expansion.

### Claim schema and predicate lowering (`nix/claims.nix`)

For each OIDC provider, `nix/claims.nix` merges `claims` with `groupsClaim`,
computes a deterministic SHA-256 `schema_hash` over the canonical JSON of the
claim fields, and optionally renders the `claims` authorization request JSON.

Alongside `SITE`, Nix writes `POLICY_INPUTS` with one named, typed condition
per native policy. An omitted selector produces `LoginOnly`. A group name
or literal claim key stays a string until the Rust build can check the
exact extraction order. A forward authentication policy keeps its position
in the site table and has no native input.

## Stage 3: Two-stage Crane caching (`nix/package.nix`)

`nix/package.nix` filters the Rust source tree with `lib.fileset.toSource` to
only `Cargo.toml`, `Cargo.lock`, `build.rs`, `gate-codegen/`, and `src/`, and
builds with `CARGO_PROFILE = "release"` (`opt-level = 3`, `lto = "thin"`,
`codegen-units = 1`):

1. **`cargoArtifacts = gateCrane.buildDepsOnly common;`** compiles and caches
   all third-party crates (Pingora, Quinn, rustls, redb, reqwest, openidconnect)
   **without** `site`.
2. **`gateCrane.buildPackage`** injects the generated site during `postPatch`
   (`cp ${site} src/site.rs`), compiles `gate`, and runs
   `cargoTestExtraArgs = "--workspace"` inside the build sandbox.

Because the workspace test suite runs during `buildPackage`, every configured
NixOS build automatically executes `configured_routing_tables_compile`, verifying
the generated selectors against a linear reference on sample paths for each
host.

## Stage 4: Build-time route and policy compilation (`build.rs`)

`build.rs` includes `src/model.rs`, `src/site.rs`, and `src/fixture.rs` via
`#[path = ...]` (with `cargo:rerun-if-changed` on all three), validates all
site index tables (`hosts`, `providers`, `policies`, `networks`), and calls
`gate_codegen::compile_host` for every host:

- Emits `$OUT_DIR/selectors.rs` (for `SITE`) and `$OUT_DIR/fixture_selectors.rs`
  (for tests), each defining `fn host_<i>(path: &[u8]) -> Option<(RouteId, Spans)>`,
  template `Piece` plans, and `static SELECTORS: [Selector; ...]`.
- **Fail-closed with compile-time validation:** there is no runtime
  route-compiler fallback. Each routing and optimization stage validates its
  output with pure slice checkers before emission; if `compile_host` returns an
  error, `build.rs` prints `gate_codegen::explain(...)` to stderr and exits with
  code `1`.

### Native OIDC dispatch

`gate-codegen/src/policy` validates every policy ID, name, and client binding,
then resolves claim names once (`policy::resolve`) into typed `ResolvedPolicy`
trees against that client's `Provider.claims`. For example, if a client uses
`groupsClaim = "teams"` and extracts `[ "department" "teams" ]`, the selector
`{ all = [ "ops" { claim.department = "finance"; } ]; }` tests slot 1 first and
reads slot 0 only when the user belongs to `ops`. Missing slots fail closed,
and the reserved `sub` selector reads the verified subject directly.

`policy::emitter` renders a single Rust dispatch function to
`$OUT_DIR/policies.rs` that matches on `(policy_id, provider_id)` using
short-circuiting `&&` and `||` over borrowed session values (denying unmatched
pairs by default). Gate re-evaluates this predicate on every protected request
after authenticating the session, including login-only policies, without caching
authorization decisions.

At runtime, `src/policy.rs` exposes a thin `Snapshot` adapter over the session's
verified subject and claim slots. The compiler also emits a diagnostic
forward-only instruction tape for tests, while only the generated native Rust
predicate executes on live traffic.

To verify the generated `policies.rs` byte for byte against an independent Lean
reference for your configuration, build
[`gateWithPolicyCheck`](/gate/internals/verification/#native-oidc-policies-gatewithpolicycheck)
(the regular package build has no Lean dependency).

## See also

- [Architecture](/gate/internals/architecture/)
- [Route selection](/gate/internals/routing-compiler/route-selection/)
- [Tagged DFA specification](/gate/internals/routing-compiler/tdfa-specification/)
