# Gate Formal Verification Architecture & Agent Swarm Specification

> **Audience:** Autonomous coding/proving agents and agent swarms continuing Gate's formal verification effort ([Issue #35](https://github.com/peigongdsd/gate/issues/35)).
> **Design rule:** Keep the **decision kernel** small and frozen; co-evolve `gate-codegen` and `verification/aeneas/` together so Rust types carry invariants and proofs stay short, modular, and fast to replay.

---

## 1. Global Theorem & Trust Boundary

Every verification artifact targets the universal build-correctness contract in [`Contract/Compiler.lean`](Contract/Compiler.lean) and [`Contract/Framework.lean`](Contract/Framework.lean):

```text
∀ config files program,
  NixValid(project(config)) ∧ codegen(config) = ok(files) ∧ rustc(files) = ok(program)
  → ∃ ok : PatternsDefined read (project config),
      PredicateCorrect rust wf program
      ∧ ∀ host ∈ hosts,
          (∀ p, Path.Canonical p → selector agrees with Spec.Routing.select)
          ∧ (∀ ctx raw, request agrees with Spec.decidePath)
```

### Trusted Computing Base (Explicitly Out of Scope)
- Nix evaluator, `rustc`, LLVM, Linux kernel (`openat2`, `SO_BINDTODEVICE`, systemd)
- Pingora, Quinn/`h3`, `rustls`, `reqwest`, `openidconnect`, `redb`, `tokio`
- Charon + Aeneas translator fidelity and standard-library external models in `verification/aeneas/*/FunsExternal.lean`
- OIDC IdP honesty, JWT/TLS cryptography, session persistence/refresh network lifecycle, HTTP response rendering & template expansion after spans are returned

---

## 2. Module Dependency DAG & Ownership Tiers

```text
Layer 0 (FROZEN KERNEL — edit only for explicit semantic changes)
  Spec/{Path,Captures,Routing,Claims,IAP,Dispatch}.lean
  Policy.lean, Refinement.lean, Native.lean, Render.lean
  Proof/{Composition,Native}.lean

Layer 1 (FROZEN TOP-LEVEL CONTRACT + STAGE INTERFACES)
  Contract/{Input,Rust,Link,Budget,Compiler,Metadata,Predicate,Literal,Parse}.lean
  Contract/Framework.lean   <-- Step 0 module boundaries & extensibility theorems

Layer 2 (THEORY & TRANSLATION-VALIDATION KERNELS — independent of Rust driver)
  TDFA/{Machine,Certificate,Dispatch,Ordered,Stack,Anchor,Inspect,Search,
        Language,Recognize,Symbolic,Bank,Layout,Selection,Tracking,
        Materialize,Pairing,Fragment,Thompson,Repeat,Wiring,Predicate,Batch}.lean

Layer 3 (CO-EVOLVING RUST COMPILER + AENEAS PROOFS — refactor together!)
  Rust crate:   gate-codegen/src/{policy/, selectors*, state.rs, plans.rs, source.rs,
                                  priority.rs, pruning.rs, closure.rs, simulation.rs,
                                  thompson.rs, tagged/} + build.rs + src/policy.rs
  Lean proofs:  verification/aeneas/{IAP/, EmitterProof.lean, ReaderProof.lean,
                                     Producer.lean, MachineRequest.lean, ...}
```

### Hard Rules for Agents / Swarms
1. **NEVER edit Layer 0 (`Spec/`, `Proof/`) or `Contract/{Input,Rust,Compiler}.lean` to "make a stuck proof pass."** If a Rust change seems to require changing Layer 0, stop and report a semantic discrepancy.
2. **Audit every theorem with `#print axioms`.** Allowed axioms ONLY: `propext`, `Quot.sound`, `Classical.choice` (or empty). Zero `sorry`, `admit`, `axiom`, `opaque`, or `native_decide` anywhere.
3. **Never treat inconclusive as accepted.** Timeouts, budget exhaustion, or unsupported features must either fail closed (`applyRequired` → `none` / build error) or retain the last verified artifact (`applyOptional` → keep original machine).
4. **Keep the independent Lean policy reference over NAMED inputs.** Even when Rust resolves names once into typed IDs/slots, Lean proofs MUST connect back to `Contract.Input` / `Spec.IAP.evalNamed` so a shared resolution bug cannot hide.

---

## 3. Merged Compiler Architecture (`gate-codegen`)

Gate keeps **one build-only compiler crate** (`gate-codegen`) with **two narrow primary compilation entry points** (one for policy, one for host routing) plus separate diagnostic/observer hooks:

### A. Policy Pipeline (`gate-codegen/src/policy/`)
| Stage | Rust Module | Input → Output | Lean Contract (`Contract/Framework.lean`) | Verification Strategy |
| --- | --- | --- | --- | --- |
| P0 · Validate | `policy/mod.rs` | `(&[Client], &[Binding], &[NativeV1]) → Result<(), String>` | `NixValid` + binding/scope/limit checks | Unit + negative mutation tests (may reject, cannot emit code) |
| P1 · Resolve (once) | `policy/resolve.rs` | `(&[Client], &[NativeV1]) → Option<Vec<ResolvedPolicy>>` | `Framework.PolicyFrontend` (agrees with `Contract.generate` & `Predicate.observed`) | **Direct Aeneas extraction** + Lean proof against named spec |
| P2a · Native Emit | `policy/emitter.rs` | `&[ResolvedPolicy] → policies.rs` (`String`) | `Framework.PolicyEmitter` (consumes ONLY resolved IR; no re-lookups) | **Direct Aeneas extraction** + round-trip `Contract.Parse` + `IAP/Runtime.lean` |
| P2b · Diagnostic Tape | `policy/tape.rs` | `&ResolvedExpr → Vec<Test>` | `Policy.compiler_correct`, `Spec.IAP.extracted_tape` | Differential + exhaustive trace tests (`policy-proof`) |

### B. Routing Pipeline (`gate-codegen/src/` + `build.rs`)
| Stage | Rust Module | Input → Output | Lean Contract (`Contract/Framework.lean`) | Verification Strategy |
| --- | --- | --- | --- | --- |
| R0 · Paired Host Input | `build.rs`, `gate-codegen/src/lib.rs` | `&[HostRoute]` (matcher + exclude + optional template) + `table_prefixes` | `Framework.HostSpec` (`ofHost_rules` eliminates parallel-slice alignment) | Type-enforced pairing + projection proof |
| R1 · Recognition & Plain DFA | `priority.rs`, `closure.rs`, `pruning.rs`, `automaton.rs`, `simulation.rs` | `HostSpec → Minimized Plain DFA` | `RouteProof`, `DfaProof`, `SimulationProof` | Direct Aeneas extraction for kernels (`priority`, `closure`, `pruning`) + **verified validator** (`simulation::check`) for minimization |
| R2 · Tagged Construction | `template.rs`, `tagged/{live,walk,interval,build,moves/seed}.rs` | `(Plain DFA, HostSpec, Plans) → Raw Tagged Graph` | `TDFA.Bank`, `TDFA.Materialize`, `TaggedProof`, `WalkProof` | Direct Aeneas extraction for pure kernels (`live`, `walk`, `interval`, `seed`) |
| R3 · Optimization Passes | `tagged/{reduce,sharing,control}.rs` + `moves/{graph,projection}.rs` | `Raw Graph → Optimized Graph` | `Framework.CheckedPass` (`applyOptional` / `applyRequired` / `applyChain`) | **Translation validation**: untrusted optimizer + Aeneas-verified checkers (`simulation::check`, `moves::projection`, `graph::check`) |
| R4 · Emission | `selectors*.rs`, `state.rs`, `plans.rs`, `tagged/{moves,emit}/` | `Checked Graph → selectors.rs` | `SelectorText`, `ModuleText`, `FilesProof`, `Producer`, `MachineRequest` | Aeneas-extracted emitters + UTF-8 source readers |

---

## 4. Writing Rust That Aeneas & Lean Love (Co-Design Rules)

Aeneas does **not** use inline Rust `#[requires]`/`#[ensures]` annotations (unlike Verus/Creusot). Instead, Rust code shape directly controls proof size and Charon extraction reliability:

### DO (keeps proofs 5–10× smaller)
1. **Use `Box<T>` for small recursive IR trees** (e.g. `ResolvedExpr::{Both, Either}(Box<Self>, Box<Self>)`). Aeneas erases `Box<T>` transparently to `T`, giving a 1-to-1 Lean inductive type with zero arena-index bounds proofs!
2. **Use `#[derive(Clone, Copy)]` newtype IDs** (`PolicyId(pub usize)`, `ProviderId(pub usize)`, `ClaimSlot(pub usize)`) and single paired structs (`HostRoute`) so invariants live in types, not parallel-slice preconditions.
3. **Separate untrusted producers from tiny pure validators.** Keep `HashMap`, `BTreeMap`, `Arc`, `format!`, heuristics, and error-message formatting in *unextracted* Rust. Put soundness-critical logic in pure, slice/index-based functions (`&[T]`, `Vec<T>`, `Option`/`Result`, simple `while` loops or structural recursion).
4. **Extract a stage boundary once, not 10 micro-functions.** Fewer Charon entrypoints mean fewer Lean "trace glue" files (`*Link.lean`, `*Input.lean`).
5. **Use trait adapters (`source::Writer`, `selectors::Writer`) ONLY at the final string-formatting boundary** so `std::fmt` stays outside Charon.

### AVOID inside Charon-extracted modules
- `HashMap`, `BTreeMap`, `BTreeSet`, `Arc<[T]>`, `Cow`, `format!`, `std::fmt::Write`
- Higher-order closures (`impl FnOnce` / `FnMut`) capturing mutable state when a direct slice loop or data enum works instead
- Returning `&mut` into nested structs inside loops (triggers complex Aeneas backward functions)
- `unwrap()` / `assert!()` inside extracted code unless preceded by an explicit, locally provable check (prefer returning `Option`/`Result` so Lean doesn't need extra panic-freedom side-conditions)

---

## 5. Extensibility Playbooks (Proven in `Contract/Framework.lean`)

### Playbook A: Adding a New Nix Policy Shorthand
*Goal:* Add Nix sugar (e.g. a role macro or shorthand attribute) without modifying `Spec/`, `Contract/`, or any emitter/runtime proof.
1. Define the shorthand's surface type `Surface`, validity `valid`, surface semantics `eval`, and lowering `desugar : Surface → Condition Allow` in Nix + a small Lean adapter file.
2. Prove **only two local lemmas** (instantiating `Framework.PolicyShorthand`):
   - `desugar_valid : valid c x → allowed c (desugar x)` (preserves depth ≤ 16, nodes ≤ 256, declared fields)
   - `desugar_eval : valid c x → eval c s x = evalCondition c s (named (desugar x))`
3. Apply `Framework.shorthand_reuses_pipeline` and `Framework.shorthand_monotonic` — all emitter, tape, short-circuit read, monotonicity, and dispatch theorems apply **unchanged**.

### Playbook B: Adding or Replacing a Routing Optimization Pass
*Goal:* Add a new DFA/TDFA optimization (state merging, register sharing, table layout) without proving optimizer internals.
1. Implement the untrusted optimizer freely in `gate-codegen` (`HashMap`, heuristics, budget trials all allowed).
2. Implement a tiny, pure, slice-only Rust validator `check(before, after, cert) -> bool` (in the Aeneas-friendly subset).
3. Prove local soundness `check m m' c = true → ∀ p, Path.Canonical p → run m' p = run m p` (instantiating `Framework.CheckedPass`).
4. Wire it via `applyOptional` (if optional/budgeted: falls back to `m` on failure) or `applyRequired` (fails closed on `false`/`none`).
5. Apply `Framework.applyChain_preserves` and `Framework.optimizer_reuses_dispatch` — all downstream routing & IAP dispatch theorems apply **unchanged**.

---

## 6. Exact Verification Commands

Run all commands from the repository root.

### CI-Required Checks (Offline Nix + Lean 4.35.0)
```sh
nix build --no-link -L .#checks.x86_64-linux.spec
nix build --no-link -L .#checks.x86_64-linux.policy-proof
nix develop -c cargo test -p gate-codegen
nix develop -c cargo fmt --check
nix develop -c cargo clippy --all-targets -- -D warnings
```

### Opt-In Contract & TDFA Checks (Lean 4.35.0)
```sh
nix build --no-link -L .#decision-contract
nix build --no-link -L .#tdfa-proof
```

### Full Aeneas Production Extraction & Replay (Lean 4.36.0 + Charon 0.1.343)
Requires pinned [Aeneas `nightly-2026.12.19-ab0f217`](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.19-ab0f217), Rust `nightly-2026-11-25` (`rustc-dev`, `rust-src`, `llvm-tools`), and Lean `4.36.0`:
```sh
CHARON_TOOLCHAIN_IS_IN_PATH=1 AENEAS_LEAN=/path/to/aeneas/backends/lean ./verification/aeneas/emitter.sh
```
Check exits non-zero if:
- Any generated Aeneas `.lean` file contains `sorry`, `axiom`, `admit`, or `opaque`
- Any Lean file produces a warning (`-DwarningAsError=true`)
- Any audited theorem depends on an axiom outside `{propext, Quot.sound, Classical.choice}`

---

## 7. Open Proof Obligations & Swarm Task Queue

| Track | Status | Files Owned | Discharged Premise / Goal | Parallelizable? |
| --- | --- | --- | --- | --- |
| **Step 0 · Framework** | Done | `verification/Contract/Framework.lean`, `verification/ARCHITECTURE.md` | Module boundaries, `PolicyShorthand`, `HostSpec`, `CheckedPass`, `MergedCompiler` | Prerequisite (complete) |
| **Step 1 · Policy Single-Pass** | In progress / Next | `gate-codegen/src/policy/*`, `verification/aeneas/IAP/*`, `EmitterProof.lean` | Resolve once into typed `ResolvedPolicy`; extract resolver + emitter; keep named Lean spec | Independent of Steps 2–5 |
| **Step 2 · Paired HostRoute** | Next | `build.rs`, `gate-codegen/src/{lib,template}.rs`, `gate-codegen/src/*tests.rs` | Replace parallel `(rules, templates)` slices with `&[HostRoute]`; narrow `compile_host` API | Independent of Step 1 |
| **Step 3 · Narrow API** | Paired with 1 & 2 | `gate-codegen/src/lib.rs`, `gate-codegen/src/policy/mod.rs` | One normal entry point each for policy and routing; isolate observers/tape diagnostics | Paired with Steps 1–2 |
| **Step 4 · Local Routing Invariants** | Open | `gate-codegen/src/{automaton,plan,tagged/*}.rs`, `verification/aeneas/*` | Private constructors per routing stage (`ParsedPattern`, `RecognitionDfa`, `TaggedLayout`, `CheckedGraph`) | Shards by stage |
| **Step 5 · Verified Optimization Checks** | Open | `gate-codegen/src/tagged/{reduce,sharing,control,verify,moves/graph}.rs`, `verification/aeneas/ReductionProof.lean` | Prove full per-pass validator soundness (register projection + quotient + EOF + simultaneous moves) and production fail-closed wiring | Independent after Step 4 |
| **Step 6 · Production Links** | Open | `nix/render.nix`, `build.rs`, `verification/aeneas/Producer.lean`, `FilesProof.lean` | (1) Nix → `NixValid` + `site.rs` metadata, (2) `ReadPattern` HIR/template lowering, (3) `Producer.Local` driver traces, (4) `FilesProof.Implements` TCB boundary | Shards across 4 sub-obligations |

### Swarm Worker Protocol
When spawning workers against this repo:
1. Assign **disjoint file ownership** from the table above using isolated workspaces (`workspace: "share"`).
2. Every worker PR/commit MUST report:
   - Exact theorem/premise discharged or simplified
   - Exact commands run and pass status (`spec`, `policy-proof`, `decision-contract`, `cargo test`, `emitter.sh`)
   - Delta in Rust LoC and Lean LoC (goal: keep both lean and growing downward where code is simplified!)
3. Escalate back to a high-reasoning lead agent if a Lean proof stalls for >4 compiler iterations — usually the Rust helper shape or induction hypothesis needs redesign, not more tactics.
