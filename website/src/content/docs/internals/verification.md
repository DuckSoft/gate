---
title: Formal verification
description: How Gate formally verifies its TDFA routing compiler, algebraic OIDC policy engine, and daemon runtime guards in Lean 4 and Aeneas, and where the trust boundary lies.
---

Reverse proxies sit at the security perimeter of every service behind them, and
their most serious bugs cluster in the same four places:

- **Path-normalization desyncs** where a proxy matches one interpretation of a
  URL path and forwards another.
- **Routing precedence inversions** where an overlapping prefix, exclusion, or
  regex pattern steals traffic from a stricter rule.
- **Capture-range bugs** where a rewrite template reads an out-of-bounds or
  stale byte slice from a regex match.
- **Access-policy miscompilation** where a claim check reads the wrong slot,
  evaluates in the wrong order, or falls back to a public route after a denial.

Because Gate compiles your NixOS configuration into host-specific Rust at build
time, the entire decision core—path canonicalization, route selection, capture
bounds, and algebraic OIDC policy evaluation—is pure, finite, and self-contained.
Instead of relying solely on test suites, Gate extracts its production Rust
compiler and daemon guards directly into **Lean 4** via **Aeneas** and proves
them against an independent specification.

For example, suppose `/reports` is public and `^/reports/([0-9]+)$` requires the
`finance` policy. On `/reports/42?format=csv`, the pattern wins with capture
group 1 spanning bytes `[9, 11)` (`42`). If `finance` denies access, Gate stops
there—the public `/reports` prefix can only win if an exclusion eliminates the
pattern *before* route selection, never as a fallback after a denial.
[The executable examples](https://github.com/peigongdsd/gate/blob/main/verification/Examples.lean)
check both cases directly against the decision specification.

## Proof architecture at a glance

Gate's proof suite under
[`verification/`](https://github.com/peigongdsd/gate/tree/main/verification)
follows a 4-tier architecture culminating in a strictly acyclic **7-layer Aeneas
proof suite** (**162 Lean modules**, **456 audited theorems**). Every theorem is
checked under `-DwarningAsError=true` with zero `sorry`, `axiom`, `admit`, or
`opaque` escape hatches, using only Lean's three standard axioms (`propext`,
`Quot.sound`, `Classical.choice`).

```text wrap=false
NixOS config ──► nix/render.nix ──► site.rs
                                       │
                   ┌───────────────────┴───────────────────┐
                   ▼                                       ▼
             gate-codegen                            SiteText.lean
                   │                                 (reads tables
                   ├──► Aeneas kernels &             back to spec)
                   │    slice validators                   │
                   ▼                                       │
      selectors.rs / policies.rs                           │
                   │                                       │
                   ├──► UTF-8 readers                      │
                   │    (Parse, PlainText, TagText)        │
                   ▼                                       │
              gate daemon                                  │
                   │                                       │
                   ├──► Aeneas runtime                     │
                   │    (canon_bytes, bounds::*, Snapshot) │
                   ▼                                       ▼
          Tier-0 Decision Spec (Spec/*.lean) & TDFA / IAP Proofs
```

- **Tier 0 (`verification/Spec/`, `verification/Proof/`):** Frozen, human-readable
  specification of path canonicalization, route precedence, regex/capture
  semantics, and algebraic policy evaluation.
- **Tier 1 (`verification/Contract/`):** Compiler contracts, fixed-format UTF-8
  readers for generated Rust (`site.rs`, `policies.rs`, `selectors.rs`), and
  framework composition theorems.
- **Tier 2 (`verification/TDFA/`):** Independent symbolic theory of tagged
  deterministic finite automata, register liveness, and move lowering.
- **Tier 3 (`verification/aeneas/`):** Production Rust from `gate-codegen/` and
  `src/` extracted through Charon and Aeneas and proved sound against Tiers 0–2.

## What is formally proved

### Algebraic IAP (end-to-end)

The [IAP verification suite](https://github.com/peigongdsd/gate/tree/main/verification/aeneas/IAP)
extracts production Rust from both the build-time policy compiler and the
serving binary:

- **Single-pass resolver and typed emitter:** `gate-codegen/src/policy/resolve.rs`
  and `emitter.rs` are extracted through Aeneas and proved against the
  independent named Lean specification (`Contract.generate`).
- **UTF-8 policy reader and short-circuit traces:** Lean parses the emitted
  `policies.rs` back from UTF-8 (`Contract/Parse.lean`) and proves that both the
  Boolean decision and the exact sequence of claim reads match the spec (for
  example, once an `any` branch succeeds, later branches read zero claims).
- **Daemon claim reader:** `src/policy.rs::Snapshot` is extracted and connected
  to the parsed policy evaluator (`IAP/Runtime.lean`) across all representable
  policy IDs, provider IDs, and claim snapshots.

### TDFA and plain routing

The [Aeneas routing proofs](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/README.md)
and [symbolic TDFA theory](https://github.com/peigongdsd/gate/blob/main/verification/TDFA/README.md)
verify every algorithmic kernel, IR, validator, and emitter in `gate-codegen`:

- **Single-source `site.rs` metadata:** `nix/render.nix` emits fixed-format
  `ROUTE_POLICIES`, `POLICY_PROVIDERS`, and `PROVIDER_SCHEMAS` constants
  referenced directly by `SITE`, decoded by `Contract/SiteText.lean` and
  differentially checked across real sites by `Contract/SiteCheck.lean`.
- **Unified regex IR and template interpolation:** `$`-template parsing
  (`interpolate.rs` → `Shared/TemplateProof.lean`) and the unified `CoreExpr` →
  7-instruction bytecode compiler (`regex_ir.rs` → `Frontend/LoweringProof.lean`,
  1-to-1 with `Spec.Regex.Inst`) are extracted directly with zero external
  definitions, discharging `ReadPattern` in `Producer.FullLocal`.
- **Automaton kernels and compile-time translation validation:** Thompson NFA
  construction, anchored ε-closure, priority scanning, pruning, subset DFA
  construction, reverse liveness, TDFA walk, register reuse, and move lowering
  are verified directly. Imperative `HashMap`/`BTreeMap` host builders and
  optimizers are checked fail-closed at compile time (zero runtime cost) by
  extracted slice validators (`moves::graph::check`, `check_projection`,
  `simulation::check`, plus 12 driver validators in `Frontend/DriverCheckProof.lean`
  and `Tagged/HostCheckProof.lean`).
- **Emitters and finite register bounds:** Plain and tagged Rust emitters (native
  branches, packed transition tables, and mixed handoffs) are paired with UTF-8
  source readers (`ModuleText`, `PlainText`, `TagText`) and word-width bounds
  (`FiniteProof`).

### Daemon call-site and runtime guards

- **Path canonicalization:** `src/routing/path.rs::canon_bytes` is extracted
  directly through Aeneas and proved both sound and complete against Tier-0
  `Spec.Path.canon` (`Shared/PathProof.lean`), guaranteeing canonical printable
  ASCII on every accepted path and identical rejection on malformed paths.
- **Runtime bounds guards:** `src/routing/bounds.rs` (`check_spans`,
  `check_route_id`, `check_group_slot`) is extracted and proved exact iff
  (`Shared/BoundsProof.lean`), wired fail-closed into `RouteTable::select` and
  `Captures::new`, alongside a compile-time `SITE.hosts.len() == SELECTORS.len()`
  assertion and `build.rs` index validation.
- **End-to-end daemon composition:** `Compose/DaemonBoundary.lean` joins
  `path::canon_bytes`, `bounds::*`, `Snapshot`, `SiteText.read`, and
  `MachineRequest.fullRequests` into a single request-pipeline theorem.

## Check a configured site

In addition to the universal proofs checked in Gate's CI, you can verify the
generated routing and policy code for your exact NixOS machine offline (replacing
`web` with your host name). Neither target activates the system or adds Lean to
your normal `system.build.gate` build closure.

### Tagged routing (`gateWithTdfaCheck`)

```sh
nix build --no-link -L .#nixosConfigurations.web.config.system.build.gateWithTdfaCheck
```

For every virtual host that compiles to a tagged DFA (a host with regex capture
templates), Gate records the automaton before optimization and reads back the
generated Rust function body from `selectors.rs`. A Lean checker decodes that
body and proves that the emitted selector agrees with the unoptimized machine
on the winning route and every requested capture endpoint for normalized paths
of any length.

For instance, if a selector switches from native match branches to a packed
transition table halfway through `/reports/42` and accidentally drops the first
digit (`2` instead of `42`), this build fails immediately. Plain capture-free
hosts are reported as skipped.

### Native OIDC policies (`gateWithPolicyCheck`)

```sh
nix build --no-link -L .#nixosConfigurations.web.config.system.build.gateWithPolicyCheck
```

This target checks **native OIDC policy generation** completely offline—no
identity provider connection or client secrets are needed:

1. Nix exports the named providers, claim schemas, and policies (keeping
   forward-auth slots in their original positions and preserving login-only
   entries).
2. Lean independently resolves claim names to numeric slots and renders the
   expected Rust `policies.rs` dispatch function, including the default denial
   arm.
3. The build compares the Rust compiler's emitted `policies.rs` against the
   Lean reference byte for byte; even a whitespace difference fails the build.

This guarantees that reordering claims or editing policies cannot silently read
the wrong slot. It cannot check whether your external identity provider actually
emits those claims—verify that against your issuer with a
[real login test](/gate/guides/dashboard/).

## Verification targets at a glance

| Check | Scope |
| --- | --- |
| Configured package tests | Run automatically during every NixOS build; compare generated selectors and capture expansion against linear and `regex` oracles. |
| `spec` (CI) | Elaborate Tier-0 decision specs and proofs, audit axioms, and replay with `leanchecker`. |
| `policy` & `policy-proof` (CI) | Run generated Rust policies against independent evaluators and verify byte-for-byte agreement with Lean (plus mutation rejections). |
| `decision-contract` (opt-in) | Check Tier-1 contracts (`Compiler`, `Framework`, `SiteText`, `Template`, `Pattern`, `Predicate`) and live `SiteCheck`. |
| `tdfa-proof` (opt-in) | Verify native, table, and mixed TDFA selectors on fixtures and the [downloads example](/gate/guides/routing-and-downloads/), including negative controls. |
| [`emitter.sh`](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/emitter.sh) & `replay.sh` (opt-in) | Extract production Rust via Charon + Aeneas and replay all 162 proof modules and 456 audited theorems across the 7-layer DAG. |
| `gateWithTdfaCheck` / `gateWithPolicyCheck` | Verify the tagged selectors and native OIDC policies generated for your specific NixOS configuration. |

## Remaining external gaps and trust boundary

The top-level compiled-program theorem (`DaemonBoundary.compiled_program` /
`Producer.fullUniversal`) makes the remaining boundaries explicit rather than
hiding them:

### Three open external / glue premises

1. **Imperative `compile_host` sequencing (`Producer.FullLocal.host`):** Every
   algorithmic kernel, emitter, and stage-output validator is verified, while
   the imperative Rust driver that sequences those stages and maintains the
   subset-interning `HashMap` is not yet extracted as one monolithic Lean
   function.
2. **Regex AST frontend (`gate-codegen/src/hir.rs` / `Pattern.Frontend`):**
   Lowering `regex_syntax::hir::Hir` to `CoreExpr` relies on the external
   `regex-syntax` parser crate; it is differentially tested against `regex` and
   abstracted in Lean as `Pattern.Frontend`.
3. **Nix module evaluation (`exports → NixValid`):** Reading generated `site.rs`
   back into decision tables is verified (`Contract/SiteText.lean`), while
   proving that Nix's own evaluator produces `NixValid` for arbitrary user
   configurations is outside Lean.

### Irreducible Trusted Computing Base (TCB)

- `rustc` and LLVM (explicitly abstracted as `FilesProof.Implements`), the Nix
  evaluator, Linux kernel (`openat2`, `SO_BINDTODEVICE`, systemd), and CPU/hardware.
- Charon + Aeneas translator fidelity and the 5 small stdlib external models in
  `verification/aeneas/{Generator,Router,Reader,Walk}/`.
- Components outside `Spec.Dispatch.decidePath`: Pingora, Quinn/`h3`, `rustls`,
  `reqwest`, `openidconnect`, `redb`, `tokio`, OIDC IdP honesty, TLS/JWT
  cryptography, and post-selection HTTP response rendering.

## Reproducing the proofs

See [`verification/ARCHITECTURE.md`](https://github.com/peigongdsd/gate/blob/main/verification/ARCHITECTURE.md)
and [`verification/README.md`](https://github.com/peigongdsd/gate/blob/main/verification/README.md)
for the complete Verified-vs-TCB audit table, module map, and clean-room
reproduction commands, or [Testing](/gate/contributing/testing/) to run
individual Nix checks.
