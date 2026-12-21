# Gate Formal Verification Architecture & Agent Swarm Specification

> **Audience:** Autonomous coding/proving agents and agent swarms continuing Gate's formal verification effort ([Issue #35](https://github.com/peigongdsd/gate/issues/35)).
> **Core Principle:** Keep the **decision kernel** small and frozen; **co-evolve `gate-codegen` and `verification/aeneas/` together** so Rust types carry local invariants and Lean proofs stay short, layered, and fast to replay.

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

### Verified Components vs. Irreducible Trusted Computing Base (TCB Audit)

| Boundary / Component | Status | Evidence / Proof Anchor |
| --- | --- | --- |
| Decision kernel (`Path.canon`, `Regex.search`, `Routing.select`, `Claims`, `IAP`, `Dispatch`, `Transform`) | **Verified (Tier 0)** | `Spec/*.lean`, `Proof/{Composition,Native,Transform}.lean` (`leanchecker`-replayed) |
| Policy single-pass resolver & native emitter (`gate-codegen/src/policy/{resolve,emitter}.rs`) | **Verified (Aeneas)** | `IAP/EmitterProof.lean` (`resolve_all_correct`, `emit_module_correct`, `accepted_source`, `iap_correct`) |
| `site.rs` decision & rewrite headers (`ROUTE_POLICIES`, `POLICY_PROVIDERS`, `PROVIDER_SCHEMAS`, `ROUTE_REWRITES`) | **Verified (Tier 1 + diff)** | `Contract/SiteText.lean` (`roundtrip`, `decode_roundtrip`), `Contract/TransformText.lean` (`readBoth_roundtrip`, `roundtrip`, `siteText_preserved`), live `Contract/SiteCheck.lean` |
| Upstream request transformation kernels (`src/proxy/transform.rs`) | **Verified (Aeneas)** | `Shared/TransformProof.lean` (8 kernel equivalence theorems), `Compose/TransformBoundary.lean` (9 end-to-end, pool-isolation, startup-encoding & non-interference theorems) |
| `$`-template interpolation (`gate-codegen/src/interpolate.rs`) | **Verified (Aeneas)** | `Contract/Template.lean`, `Shared/TemplateProof.lean`, `Tagged/GroupSlots.lean` |
| Core regex IR & 7-inst bytecode (`gate-codegen/src/regex_ir.rs`) | **Verified (Aeneas)** | `Contract/Pattern.lean`, `Frontend/{PatternPairing,PatternRecognize,LoweringProof}.lean`, `Tagged/ProgramTracker.lean` |
| NFA/Thompson, ε-closure, priority, pruning, TDFA walk, intervals, moves, reduction, packed & native emitters | **Verified (Aeneas)** | `Frontend/*`, `Tagged/*`, `Plain/*`, `Emit/*` + compile-time validators (`Frontend/DriverCheckProof.lean`, `Tagged/HostCheckProof.lean`) |
| Daemon path canonicalizer (`src/routing/path.rs::canon_bytes`) | **Verified (Aeneas)** | `Shared/PathProof.lean` (`canon_bytes_eq`, `canon_bytes_canonical`) against Tier-0 `Spec.Path.canon` |
| Daemon capture-span, route-ID & group-slot guards (`src/routing/bounds.rs`) | **Verified (Aeneas)** | `Shared/BoundsProof.lean` (`check_spans_iff`, `check_spans_valid`, `check_route_id_iff`, `check_group_slot_iff`) |
| Daemon policy `Snapshot` claim reader (`src/policy.rs`) | **Verified (Aeneas)** | `IAP/ReaderProof.lean`, `IAP/Runtime.lean`, `Compose/DaemonBoundary.lean` (`request_with_extracted_path`, `selector_guards`) |
| Compile-time & build-time wiring guards (`build.rs::validate_site`, `SITE.hosts.len() == SELECTORS.len()`) | **Checked at build/compile** | Const assert in `src/routing.rs` + `build.rs` index checks (`hosts`, `providers`, `policies`, `networks`) |
| Imperative host driver orchestration (`compile_host` control flow, `hir.rs` regex AST lowering, Nix export `exports → NixValid`) | **Open formal glue** | Validated at stage boundaries by extracted checkers (`DriverCheckProof`, `HostCheckProof`, `GraphProof`, `ReductionProof`), differentially tested; not yet one monolithic extracted `compile_host` |
| `rustc`, LLVM, CPU/hardware, Linux kernel (`openat2`, `SO_BINDTODEVICE`, systemd), Nix evaluator | **Irreducible TCB** | Explicitly abstracted as `FilesProof.Implements` (`DaemonBoundary.compiled_program`) |
| Charon + Aeneas translator & 5 stdlib external models (`{Generator,Router,Reader,Walk}/{Types,Funs}External.lean`) | **Irreducible TCB** | Audited zero `sorry`/`axiom`/`admit`/`opaque` in all extracted `.lean` files |
| Pingora, Quinn/`h3`, `rustls`, `reqwest`, `openidconnect`, `redb`, `tokio`, OIDC IdP honesty, JWT/TLS crypto, post-selection HTTP response & template rendering | **Out of decision contract** | Outside `Spec.Dispatch.decidePath` |

---

## 2. Repository Ownership Tiers (4 Global Tiers)

```text
Tier 0 · FROZEN DECISION KERNEL (edit ONLY for explicit semantic spec changes)
  Spec/{Path,Captures,Routing,Claims,IAP,Dispatch}.lean
  Policy.lean, Refinement.lean, Native.lean, Render.lean
  Proof/{Composition,Native}.lean

Tier 1 · FROZEN TOP-LEVEL CONTRACT + STAGE INTERFACES
  Contract/{Input,Rust,Link,Budget,Compiler,Metadata,Predicate,Literal,Parse}.lean
  Contract/SiteText.lean    <-- Concrete `site.rs` UTF-8 metadata reader & universal round-trip (Step 6a)
  Contract/SiteCheck.lean   <-- Live differential checker for real `nix/render.nix` `site.rs` outputs
  Contract/Template.lean    <-- Independent `$`-template interpolation spec & invariants (Step 6b-i)
  Contract/Pattern.lean     <-- Independent `CoreExpr` -> 7-inst bytecode compiler & concrete `ReadPattern` (Step 6b-ii)
  Contract/Framework.lean   <-- Merged-compiler contracts & extensibility theorems

Tier 2 · INDEPENDENT TDFA THEORY & TRANSLATION-VALIDATION KERNELS
  TDFA/{Machine,Certificate,Dispatch,Ordered,Stack,Anchor,Inspect,Search,
        Language,Recognize,Symbolic,Bank,Layout,Selection,Tracking,
        Materialize,Pairing,Fragment,Thompson,Repeat,Wiring,Predicate,Batch}.lean

Tier 3 · CO-EVOLVING RUST COMPILER + 7-LAYER AENEAS PROOF SUITE
  Rust crate:   gate-codegen/src/{lib.rs, policy/, selectors*, state.rs, plans.rs,
                                  source.rs, priority.rs, pruning.rs, closure.rs,
                                  simulation.rs, thompson.rs, template.rs, tagged/}
                + build.rs + src/policy.rs
  Lean proofs:  verification/aeneas/{Shared,IAP,Frontend,Tagged,Plain,Emit,Compose}/
```

### Hard Invariants for All Agents / Swarms
1. **NEVER edit Tier 0 (`Spec/`, `Proof/`) or `Contract/{Input,Rust,Compiler}.lean` to make a stuck proof pass.** If a Rust change seems to require editing Tier 0, stop and report a semantic discrepancy.
2. **Audit every new/modified theorem with `#print axioms`.** Allowed axioms ONLY: `{propext, Quot.sound, Classical.choice}` (or empty). Zero `sorry`, `admit`, `axiom`, `opaque`, or `native_decide`.
3. **Never treat inconclusive as accepted.** Timeouts, budget exhaustion, or unsupported features must either fail closed (`Framework.CheckedPass.applyRequired` → `none` / build error) or keep the last verified artifact (`Framework.CheckedPass.applyOptional` → original machine).
4. **Keep the independent Lean policy reference over NAMED inputs.** Even though Rust resolves names once into typed IDs/slots (`ResolvedPolicy`), Lean proofs MUST connect back to `Contract.Input` / `Contract.generate` / `Spec.IAP.evalNamed` so a shared name-resolution bug cannot hide.
5. **Respect the 7-layer DAG in `verification/aeneas/`.** Never add upward or cross-layer cycles; [`aeneas/emitter.sh`](aeneas/emitter.sh) enforces layer order at Lean compile time by staging each layer into `$scratch` only when reached.

---

## 3. Merged Compiler Architecture (`gate-codegen`)

Gate keeps **one build-only compiler crate** (`gate-codegen`) with **two narrow primary entry points**:

- **Policy primary entry point:** `gate_codegen::policy::generate(&[Client], &[Binding], &[NativeV1]) -> Result<String, String>`
  - Diagnostic tape (separate): `gate_codegen::policy::compile(...)` (reuses the same `ResolvedPolicy` output of `policy::resolve`)
- **Routing primary entry point:** `gate_codegen::compile_host(HostInput<'_>) -> Result<Compiled>` where `HostInput { routes: &[Rule], table_prefixes: &[&str] }` and each `Rule` pairs its matcher, exclusions, and `template: Option<&str>`

### A. Policy Pipeline (`gate-codegen/src/policy/`)
| Stage | Rust File (LoC) | Input → Output | Lean Contract | Verification Status |
| --- | --- | --- | --- | --- |
| P0 · Validate | `policy/mod.rs` (225) | `(&[Client], &[Binding], &[NativeV1]) → Result<(), String>` | `NixValid` + schema/scope/limit checks | Unit + negative mutation tests (may reject, cannot rewrite IR) |
| P1 · Resolve (once) | `policy/resolve.rs` (142), `resolved.rs` (49) | `(&[Client], &[NativeV1]) → Option<Vec<ResolvedPolicy>>` | `Framework.PolicyFrontend`, `EmitterProof.resolve_all_correct` | **Extracted & verified in Aeneas** against named `Contract.generate` |
| P2a · Native Emit | `policy/emitter.rs` (90) | `&[ResolvedPolicy] → policies.rs` (`String`) | `Framework.PolicyEmitter`, `EmitterProof.emit_module_correct` | **Extracted & verified in Aeneas** (consumes ONLY resolved IR; zero lookups) + `Contract.Parse` + `IAP/Runtime.lean` |
| P2b · Diagnostic Tape | `policy/tape.rs` (101) | `&[ResolvedPolicy] → Vec<Test>` | `Policy.compiler_correct`, `Spec.IAP.extracted_tape` | Differential + exhaustive trace tests (`policy-proof`), shares P1 IR |

### B. Routing Pipeline (`gate-codegen/src/` + `build.rs`)
| Stage | Rust Files | Input → Output | Lean Contract | Verification Strategy |
| --- | --- | --- | --- | --- |
| R0 · Paired Host Input | `build.rs`, `lib.rs`, `template.rs` | `HostInput { routes: &[Rule], table_prefixes }` | `Framework.HostSpec` (`ofHost_rules`) | Type-enforced route/template pairing (no parallel slice mismatch) |
| R1 · Recognition & Plain DFA | `priority.rs`, `closure.rs`, `pruning.rs`, `automaton.rs`, `simulation.rs` | `HostInput → Minimized Plain DFA` | `Frontend/{RouteProof,DfaProof,DriverCheckProof}.lean`, `Shared/SimulationProof.lean` | Direct Aeneas extraction for pure kernels (`priority`, `closure`, `pruning`) + verified compile-time validators (`check_sorted_set`, `check_rank_order`, `check_roles`, `check_classes`, `simulation::check`) |
| R2 · Tagged Construction | `template.rs`, `tagged/{live,walk,interval,build,moves/seed}.rs` | `(Plain DFA, HostInput, Plans) → Raw Tagged Graph` | `TDFA/{Bank,Materialize}.lean`, `Tagged/{TaggedProof,WalkProof,HostCheckProof}.lean` | Direct Aeneas extraction for pure kernels (`live`, `walk`, `interval`, `seed`) + verified compile-time liveness validator (`live::check_live`) |
| R3 · Optimization Passes | `tagged/{reduce,sharing,control}.rs` + `moves/{graph,projection}.rs` | `Raw Graph → Optimized Graph` | `Framework.CheckedPass` (`applyOptional` / `applyRequired` / `applyChain`) | **Translation validation**: untrusted optimizer + Aeneas-verified checkers (`simulation::check`, `moves::projection`, `graph::check`) |
| R4 · Emission | `selectors*.rs`, `state.rs`, `plans.rs`, `tagged/{moves,emit}/` | `Checked Graph → selectors.rs` | `Tagged/HostCheckProof.lean`, `Compose/{SelectorText,ModuleText,FilesProof,Producer,MachineRequest}.lean` | Aeneas-extracted emitters + compile-time validators (`is_terminal`, `max_count`, `check_partition`, `check_row`, `check_addresses`, `check_groups`) + UTF-8 source readers |

---

## 4. Strict 7-Layer Proof DAG (`verification/aeneas/`)

All 164 Aeneas proof modules (~31,617 LoC; 473 audited theorems) are organized into 7 strictly acyclic directories. Each layer may import ONLY lower-numbered layers (plus `Loops`, Tier 0–2 specs, and extracted Rust crates). `emitter.sh` copies each layer's files into `$scratch` only when that layer is compiled, so **Lean rejects any upward or cyclic import at compile time**.

```text
Layer 0 · Shared/    (13 files,  5,933 LoC)  deps: []
Layer 1 · IAP/       ( 9 files,  1,254 LoC)  deps: [Shared]
Layer 2 · Frontend/  (45 files, 10,519 LoC)  deps: [Shared, IAP*]
Layer 3 · Tagged/    (37 files,  5,924 LoC)  deps: [Shared, Frontend]
Layer 4 · Plain/     (11 files,  1,198 LoC)  deps: [Shared, Frontend, Tagged*]
Layer 5 · Emit/      (35 files,  4,618 LoC)  deps: [Shared, Tagged, Plain]
Layer 6 · Compose/   (14 files,  2,171 LoC)  deps: [Shared, IAP, Emit]
```
*(Narrow cross-layer bridges marked `*`: `Frontend/RouteProof → IAP/EmitterProof`; `Plain/PlainEmitProof → Tagged/NativeProof`; `Plain/PlacementProof → Tagged/DispatchProof`.)*

| Layer | Directory | Key Entry-Point Modules & Theorems | What Workers Own Here |
| --- | --- | --- | --- |
| 0 | `Shared/` | [`Writer.lean`](aeneas/Shared/Writer.lean), [`TemplateProof.lean`](aeneas/Shared/TemplateProof.lean), [`PathProof.lean`](aeneas/Shared/PathProof.lean), [`BoundsProof.lean`](aeneas/Shared/BoundsProof.lean), [`TransformProof.lean`](aeneas/Shared/TransformProof.lean), [`SimulationProof.lean`](aeneas/Shared/SimulationProof.lean), [`ModuleProof.lean`](aeneas/Shared/ModuleProof.lean), [`PlanProof.lean`](aeneas/Shared/PlanProof.lean), [`RangeProof.lean`](aeneas/Shared/RangeProof.lean), [`ArrayProof.lean`](aeneas/Shared/ArrayProof.lean) | UTF-8 literal writer, `$`-template interpolation (`TemplateProof.parse_correct`), daemon path canonicalizer (`PathProof.canon_bytes_eq`), daemon span/route/slot bounds (`BoundsProof`), upstream request transformation kernels (`TransformProof`), control-map validator (`check_sound`), module/plan/range/array helpers |
| 1 | `IAP/` | [`Lookup.lean`](aeneas/IAP/Lookup.lean), [`Expression.lean`](aeneas/IAP/Expression.lean), [`Dispatch.lean`](aeneas/IAP/Dispatch.lean), [`EmitterProof.lean`](aeneas/IAP/EmitterProof.lean), [`ReaderProof.lean`](aeneas/IAP/ReaderProof.lean), [`Runtime.lean`](aeneas/IAP/Runtime.lean) | Single-pass policy resolver (`resolve_all_correct`), typed emitter (`emit_module_correct`), runtime `Snapshot` reader (`Runtime.accepted`, `Runtime.claims`) |
| 2 | `Frontend/` | [`PatternPairing.lean`](aeneas/Frontend/PatternPairing.lean), [`PatternRecognize.lean`](aeneas/Frontend/PatternRecognize.lean), [`LoweringProof.lean`](aeneas/Frontend/LoweringProof.lean), [`DriverCheckProof.lean`](aeneas/Frontend/DriverCheckProof.lean), [`PriorityProof.lean`](aeneas/Frontend/PriorityProof.lean), [`ClosureProof.lean`](aeneas/Frontend/ClosureProof.lean), [`PruningProof.lean`](aeneas/Frontend/PruningProof.lean), [`RouteProof.lean`](aeneas/Frontend/RouteProof.lean), [`DfaProof.lean`](aeneas/Frontend/DfaProof.lean), [`LiveSetProof.lean`](aeneas/Frontend/LiveSetProof.lean) | Unified `CoreExpr` → 7-instruction bytecode (`RegexIr` extraction, pairing, anchoring, universal recognition equivalence), NFA/Thompson, ε-closure, priority, pruning, subset DFA, host recognition, compile-time driver validators (`check_sorted_set`, `check_rank_order`, `check_roles`, `check_classes`, `check_live`) |
| 3 | `Tagged/` | [`ProgramTracker.lean`](aeneas/Tagged/ProgramTracker.lean), [`GroupSlots.lean`](aeneas/Tagged/GroupSlots.lean), [`GraphModel.lean`](aeneas/Tagged/GraphModel.lean), [`WalkProof.lean`](aeneas/Tagged/WalkProof.lean), [`ReuseProof.lean`](aeneas/Tagged/ReuseProof.lean), [`TaggedProof.lean`](aeneas/Tagged/TaggedProof.lean), [`MovesProof.lean`](aeneas/Tagged/MovesProof.lean), [`ProjectionProof.lean`](aeneas/Tagged/ProjectionProof.lean), [`ReductionProof.lean`](aeneas/Tagged/ReductionProof.lean), [`HandoffProof.lean`](aeneas/Tagged/HandoffProof.lean), [`PackedProof.lean`](aeneas/Tagged/PackedProof.lean), [`NativeProof.lean`](aeneas/Tagged/NativeProof.lean), [`HostCheckProof.lean`](aeneas/Tagged/HostCheckProof.lean), [`DispatchProof.lean`](aeneas/Tagged/DispatchProof.lean) | 1-to-1 `ProgramTracker` (`owner := id`, `aux := []`), group slot mapping (`GroupSlots.from_parse`), tagged walk, interval/reuse allocation, move lowering, whole-graph projection & quotient validators (`projectionPass` / `quotientPass`), packed & native dispatch tables, host emission validators (`checked_live_*`, `is_terminal_sound`, `max_count_sound`, `check_partition_layout`, `check_row_sound`, `check_addresses_sound`, `check_groups_choose`) |
| 4 | `Plain/` | [`PlainEmitProof.lean`](aeneas/Plain/PlainEmitProof.lean), [`PlainLayoutProof.lean`](aeneas/Plain/PlainLayoutProof.lean), [`PlacementProof.lean`](aeneas/Plain/PlacementProof.lean) | Capture-free (plain) DFA emission, layout, column scanning, row placement |
| 5 | `Emit/` | [`SourceProof.lean`](aeneas/Emit/SourceProof.lean), [`FiniteProof.lean`](aeneas/Emit/FiniteProof.lean), [`GraphProof.lean`](aeneas/Emit/GraphProof.lean), [`DecisionProof.lean`](aeneas/Emit/DecisionProof.lean), [`PlainText.lean`](aeneas/Emit/PlainText.lean), [`TagText.lean`](aeneas/Emit/TagText.lean), [`TagDriver.lean`](aeneas/Emit/TagDriver.lean) | Rust source printers, lex/parse roundtrips, bounded `usize` register-machine execution, panic-free `CheckedGraph` validator (`GraphProof.validated`) |
| 6 | `Compose/` | [`LinkProof.lean`](aeneas/Compose/LinkProof.lean), [`SelectorText.lean`](aeneas/Compose/SelectorText.lean), [`ModuleText.lean`](aeneas/Compose/ModuleText.lean), [`FilesProof.lean`](aeneas/Compose/FilesProof.lean), [`StreamProof.lean`](aeneas/Compose/StreamProof.lean), [`Producer.lean`](aeneas/Compose/Producer.lean), [`MachineRequest.lean`](aeneas/Compose/MachineRequest.lean), [`DaemonBoundary.lean`](aeneas/Compose/DaemonBoundary.lean), [`TransformBoundary.lean`](aeneas/Compose/TransformBoundary.lean) | Host streaming, module text assembly, concrete `SiteText.read` + `Pattern.read` corollaries (`Producer.{FullLocal,fullSource,fullRequests,fullUniversal}`, `MachineRequest.fullRequests`), daemon call-site & TCB composition (`DaemonBoundary`), and end-to-end request transformation composition & non-interference (`TransformBoundary`) |

---

## 5. Writing Rust That Aeneas & Lean Love (Empirically Verified Co-Design Rules)

Aeneas (`nightly-2026.12.19-ab0f217` + Charon `0.1.343`) does **not** use inline Rust `#[requires]`/`#[ensures]` annotations. Instead, Rust code shape directly determines whether Charon/Aeneas succeeds cleanly and how small the Lean proofs stay. All 8 rules below were empirically validated across Steps 1, 4, and 5:

### DO (keeps extracted Lean clean and proofs 5–10× smaller)
1. **Use `Box<T>` for small recursive IR trees** (e.g. `ResolvedExpr::{Both, Either}(Box<Self>, Box<Self>)`). Aeneas erases `Box<T>` transparently to `T`, yielding a direct 1-to-1 Lean inductive type with zero arena-index bounds proofs.
2. **Use `#[derive(Clone, Copy)]` newtype IDs and leaf enums** (`PolicyId(usize)`, `ProviderId(usize)`, `ClaimSlot(usize)`, `ResolvedAtom::{Subject, Member}`). Wrapping `Copy` leaf payloads in a `Copy` enum and passing `*a` to a helper avoids Aeneas's reborrow bug when matching multi-field enum variants containing `&'static str`.
3. **Prefer simple tail recursion (`fn f(..., i: usize)`) over `while` loops when iterating `&[T]` whose elements contain `&'static str`.** Aeneas `-loops-to-rec` rejects `while` loops over slices of borrowed-string structs with `unsupported nested borrows`, whereas explicit tail-recursive functions translate directly with zero `trait Row: Copy` hacks.
4. **Factor conditional `&mut W` writes into tiny helpers** (e.g. `fn paren(out: &mut W, parent: bool, all: bool, ch: char)`). Inline `if wrap { out.character(ch); }` inside recursive `&mut W` functions can trigger Aeneas `Could not match the contexts` errors.
5. **Write explicit `match opt { Some(x) => ..., None => None }` (with `#[allow(clippy::manual_map)]`) instead of `?` or `.map(...)`** inside Charon-extracted functions to avoid generating `Try` / `ControlFlow` / `FnOnce` trait boilerplate in Lean.
6. **Never shadow a Rust module name with a local variable** (e.g., avoid `let resolved = ...` when `pub mod resolved;` exists in the same crate). Aeneas qualifies enum constructors as `resolved.ResolvedCondition.Require`, which Lean parses as a field projection on the local variable!
7. **Pass `impl Fn(...)` by reference (`&impl Fn(...)`) into any helper whose `while` loop uses early `return`.** Taking `impl Fn` by value keeps a non-`Copy` generic drop in scope across early `return`, triggering Aeneas `Early returns inside of loops are not supported yet` (validated in `moves/graph.rs`: `check` delegates to `check_rows(&op, &groups)`, and `check_projection` delegates to `check_projected_rows(&layout, &old_op, &new_op)`).
8. **Factor nested enum matches (`Option<Enum>`) inside `while` loops into a 1-line helper function** (e.g. `fn is_initial_slot(slot: Option<Source>) -> bool`) to avoid `Not allowed to expand enumerations with several variants`, and write explicit `match` helpers for `Option<u32>` equality (`same_winner`) to avoid stdlib `Option::PartialEq` noise in Lean.
9. **Emit single-source-of-truth fixed-format `const` tables at the top of generated Rust files instead of writing general Rust AST parsers in Lean.** In `nix/render.nix`, `ROUTE_POLICIES`, `POLICY_PROVIDERS`, and `PROVIDER_SCHEMAS` are emitted in fixed line-per-entry syntax at the top of `site.rs` and referenced directly by `SITE` (checked at const-eval via `AuthBackend::{oidc,forward}`). `Contract/SiteText.lean` reuses `Contract/Literal.lean` directly with zero custom AST/lexer, proving `SiteText.roundtrip` for any trailing Rust body `tail`.
10. **Split sequential `while` loops that contain early `return` into separate single-loop helper functions** (and annotate primitive `%` checks with `#[allow(clippy::manual_is_multiple_of)]`). Aeneas rejects even non-nested sequential `while` loops with early `return` in the same function (`Returns inside of nested loops are not supported yet`); keeping one loop per helper extracts cleanly and produces small, flat Lean recursion (`selectors/ranges.rs`, `priority.rs`, `closure.rs`, `cells.rs`).

### AVOID inside Charon-extracted modules
- `HashMap`, `BTreeMap`, `BTreeSet`, `Arc<[T]>`, `Cow`, `format!`, `std::fmt::Write`
- Higher-order closures (`impl FnOnce` / `FnMut`) capturing mutable state when a direct slice helper or data enum works
- Returning `&mut` into nested structs inside loops (triggers complex Aeneas backward functions)
- `unwrap()` / `assert!()` inside extracted code — return `Option` / `Result` instead so Lean needs zero panic-freedom side-conditions
- Putting untrusted heuristics / error-message formatting inside extracted functions — keep them in unextracted Rust and extract only the pure slice-based validator or IR emitter

---

## 6. Extensibility Playbooks (Proven in `Contract/Framework.lean`)

### Playbook A: Adding a New Nix Policy Shorthand
*Goal:* Add Nix policy sugar without editing Tier 0 (`Spec/`), Tier 1 (`Contract/`), or any emitter/runtime proof.
1. Define the shorthand's surface type `Surface`, validity `valid`, surface semantics `eval`, and lowering `desugar : Surface → Condition Allow` in Nix + a small Lean adapter file.
2. Prove **only two local lemmas** (instantiating `Framework.PolicyShorthand`):
   - `desugar_valid : valid c x → allowed c (desugar x)` (preserves depth ≤ 16, nodes ≤ 256, declared fields)
   - `desugar_eval : valid c x → eval c s x = evalCondition c s (named (desugar x))`
3. Apply `Framework.shorthand_reuses_pipeline` and `Framework.shorthand_monotonic` — all emitter, tape, short-circuit read, monotonicity, and dispatch theorems apply **unchanged**.

### Playbook B: Adding or Replacing a Routing Optimization Pass
*Goal:* Add a new DFA/TDFA optimization (state merging, register sharing, table layout) without proving optimizer internals.
1. Implement the untrusted optimizer freely in `gate-codegen` (`HashMap`, heuristics, budget trials all allowed).
2. Implement a tiny, pure, slice-only Rust validator `check(before, after, cert) -> bool` following the Aeneas rules in Section 5.
3. Prove local soundness `check m m' c = true → ∀ p, Path.Canonical p → run m' p = run m p` (instantiating `Framework.CheckedPass`).
4. Wire it via `applyOptional` (optional/budgeted: falls back to `m` on failure) or `applyRequired` (fails closed on `false`/`none`).
5. Apply `Framework.applyChain_preserves` and `Framework.optimizer_reuses_dispatch` — all downstream routing & IAP dispatch theorems apply **unchanged**.

---

## 7. Exact Verification Commands

Run all commands from the repository root (`gate-verify` / `gate`).

### CI-Required Checks (Offline Nix + Lean 4.35.0 + Rust 1.95)
```sh
nix build --no-link -L .#checks.x86_64-linux.spec
nix build --no-link -L .#checks.x86_64-linux.policy-proof
nix develop -c cargo fmt --check
nix develop -c cargo clippy -p gate-codegen --all-targets -- -D warnings
nix develop -c cargo test -p gate-codegen
nix develop -c cargo check --tests --benches
```

### Opt-In Contract & TDFA Theory Checks (Lean 4.35.0)
```sh
nix build --no-link -L .#decision-contract
nix build --no-link -L .#tdfa-theory
```

### Full 7-Layer Aeneas Extraction & Replay (Lean 4.36.0 + Charon 0.1.343)
Requires pinned [Aeneas `nightly-2026.12.19-ab0f217`](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.19-ab0f217), Rust `nightly-2026-11-25` (`rustc-dev`, `rust-src`, `llvm-tools`), and Lean `4.36.0`:
```sh
AENEAS_DIST="/path/to/aeneas-dist"
export AENEAS_LEAN="$AENEAS_DIST/backends/lean"
export RUSTUP_TOOLCHAIN="nightly-2026-11-25"
SYSROOT=$(rustc --print sysroot)
export LD_LIBRARY_PATH="$SYSROOT/lib:${LD_LIBRARY_PATH:-}"
export PATH="$AENEAS_DIST:/path/to/lean-4.36.0/bin:$SYSROOT/bin:$PATH"
export CHARON_TOOLCHAIN_IS_IN_PATH=1

./verification/aeneas/emitter.sh   # ~4m  (all 162 modules, 456 audited theorems)
```
`emitter.sh` exits non-zero if:
- Any generated Aeneas `.lean` file contains `sorry`, `axiom`, `admit`, or `opaque`
- Any Lean file produces a warning (`-DwarningAsError=true`)
- Any layer imports a higher-numbered layer (compile-time DAG violation)
- Any audited theorem depends on an axiom outside `{propext, Quot.sound, Classical.choice}`

---

## 8. Completed Milestones & Open Swarm Task Queue

| Track | Status | Files Owned | Discharged Premise / Goal | Parallelizable? |
| --- | --- | --- | --- | --- |
| **Step 0 · Framework** | **Done** | `verification/Contract/Framework.lean`, `verification/ARCHITECTURE.md` | Module boundaries, `PolicyShorthand`, `HostSpec`, `CheckedPass`, `MergedCompiler` | Prerequisite (complete) |
| **Step 1 · Policy Single-Pass** | **Done** | `gate-codegen/src/policy/*`, `verification/aeneas/IAP/*`, `Compose/Producer.lean` | Resolve once into typed `ResolvedPolicy`; extract resolver + 90-LoC emitter; verify both against named `Contract.generate` | Complete |
| **Step 2 · Paired HostRoute** | **Done** | `build.rs`, `gate-codegen/src/{lib,template}.rs`, tests | Pair `Rule.template: Option<&str>` inside `HostInput<'a>`; remove parallel-slice mismatch | Complete |
| **Step 3 · Narrow Compiler API** | **Done** | `gate-codegen/src/lib.rs`, `gate-codegen/src/policy/mod.rs` | Single primary entry points (`policy::generate`, `compile_host`); isolate `policy::compile` | Complete |
| **Aeneas 7-Layer DAG** | **Done** | `verification/aeneas/{Shared,IAP,Frontend,Tagged,Plain,Emit,Compose}/`, `emitter.sh`, docs | Reorganize all proof modules into strict 7-layer compile-time-enforced DAG; 0 broken doc links | Complete |
| **Step 4 · Local Routing Invariants** | **Done** | `gate-codegen/src/{automaton,plan,emit,lib}.rs`, `gate-codegen/src/tagged/{mod,build,reference,emit*}.rs` | Private stage types (`RecognitionDfa`, `Plan`, `CheckedGraph`, `CheckedRaw`); emitters & observers can only consume `moves::graph::check`-validated graphs; fail-closed `Result` errors | Complete |
| **Step 5 · Verified Optimization Checks** | **Done** | `gate-codegen/src/tagged/{moves.rs,moves/graph.rs,reduce.rs,control.rs}`, `verification/aeneas/Tagged/{GraphModel,ProjectionProof,ReductionProof}.lean`, `Emit/{GraphProof,GraphInput}.lean` | Panic-free extracted whole-graph validators (`moves::graph::check`, `check_projection`, `simulation::check` on `Row`); `applyOptional` fallback for `share` & `control::reduce`, `applyRequired` fail-closed for `compact`; direct `Framework.CheckedPass` instances (`projectionPass`, `quotientPass`) | Complete |
| **Step 6a · `site.rs` Metadata & Single-Source Header** | **Done** | `nix/render.nix`, `src/model.rs`, `src/site.rs`, `build.rs`, `verification/Contract/{SiteText,SiteCheck,Audit}.lean`, `verification/study.nix`, `verification/aeneas/Compose/{Producer,MachineRequest}.lean`, `verification/aeneas/emitter.sh` | Single-source-of-truth `ROUTE_POLICIES` / `POLICY_PROVIDERS` / `PROVIDER_SCHEMAS` header referenced directly by `SITE` (+ `build.rs::validate_site`); concrete `SiteText.read` reusing `Contract.Literal` (zero custom Rust AST/lexer); universal `SiteText.roundtrip` & `decode_roundtrip`; discharges abstract `SiteReader` in `Producer.{SiteLocal,siteSource,siteRequests,siteUniversal}` and `MachineRequest.siteRequests`; live differential check (`SiteCheck.lean`) across 8 real sites + 4 mutation rejections | Complete |
| **Step 6b-i · Template Interpolation** | **Done** | `gate-codegen/src/{interpolate,template,lib}.rs`, `verification/Contract/{Template,Audit}.lean`, `verification/study.nix`, `verification/aeneas/Shared/TemplateProof.lean`, `verification/aeneas/Tagged/GroupSlots.lean`, `verification/aeneas/emitter.sh` | Pure slice-only `$`-interpolation parser (`interpolate::parse`) with O(1) stack & zero `HashMap`/`regex_automata::interpolate`, differentially tested against `regex::Captures::expand`; independent Lean spec (`Contract/Template.lean`: `groups_nodup`, `groups_lt`, `piece_slots_lt`, `no_dollar_groups`, `groups_eq_dedup`); Aeneas extraction & proof (`TemplateProof.parse_correct`, `GroupSlots.from_parse`) | Complete |
| **Step 6b-ii · Core Regex IR & `ReadPattern`** | **Done** | `gate-codegen/src/{regex_ir,hir,automaton,template,tagged/search}.rs`, `verification/Contract/{Pattern,Audit}.lean`, `verification/aeneas/Frontend/{PatternPairing,PatternRecognize,LoweringProof,LanguageProof,HostProof,TerminalProof}.lean`, `verification/aeneas/Tagged/ProgramTracker.lean`, `verification/aeneas/Compose/{Producer,MachineRequest}.lean`, `verification/aeneas/emitter.sh` | Unified `CoreExpr` + 7-instruction bytecode `Program` (1-to-1 with `Spec.Regex.Inst`) replacing opaque `regex_automata::NFA` in `tagged/search.rs`; extracted via Aeneas (`RegexIr.lean`) with zero external defs; independent `Contract/Pattern.lean` + concrete `Pattern.read` discharging `ReadPattern` in `Producer.{FullLocal,fullSource,fullRequests,fullUniversal}` & `MachineRequest.fullRequests`; universal pairing (`compile_paired`), anchoring (`compile_anchored`), recognition equivalence (`compile_recognizes`, `HostProof.MainCall.direct`), extracted compiler equivalence (`LoweringProof`), and 1-to-1 `ProgramTracker` (`owner := id`, `aux := []`) including `range.start <= hi` guard verification | Complete |
| **Step 6c · Host Driver Validation** | **Done** | `gate-codegen/src/{priority,closure,automaton,emit,tests}.rs`, `gate-codegen/src/selectors/ranges.rs`, `gate-codegen/src/tagged/{live,mod,build,emit,moves/graph,emit/table,emit/table/cells}.rs`, `verification/aeneas/Frontend/DriverCheckProof.lean`, `verification/aeneas/Tagged/HostCheckProof.lean`, `verification/aeneas/emitter.sh` | Compile-time pure slice validators (`check_sorted_set`, `contains_sorted`, `check_rank_order`, `check_roles`, `check_classes`, `check_live`, `is_terminal`, `max_count`, `check_partition`, `check_row`, `check_addresses`, `check_groups`) wired fail-closed across all host driver builders (zero runtime overhead; keeps fast `HashMap`/`BTreeMap` builders; removes `assert!`/`std::ptr::eq`/`.unwrap()`); 23 new audited Lean theorems proving soundness of every validator | Complete |
| **Step 6d · Backend & Daemon Call-Site** | **Done** | `src/routing/{path,bounds,captures}.rs`, `src/routing.rs`, `build.rs`, `verification/aeneas/Shared/{PathProof,BoundsProof}.lean`, `verification/aeneas/Compose/DaemonBoundary.lean`, `verification/aeneas/emitter.sh` | Pure Aeneas-extracted daemon path canonicalizer (`path::canon_bytes`, exact iff equivalence to Tier-0 `Spec.Path.canon`) and runtime span/route/slot bounds validators (`bounds::{check_spans,check_route_id,check_group_slot}`); compile-time `SITE.hosts.len() == SELECTORS.len()` const assert + `build.rs` network index validation + fail-closed `RouteTable::select` & `Captures::new` checks; end-to-end daemon pipeline composition (`DaemonBoundary`) and explicit Verified-vs-TCB audit table | Complete |

### Swarm Worker Protocol
When spawning autonomous workers on this branch (`verify/compiler-framework`):
1. Assign **disjoint file ownership** from Step 6a–6d using isolated git worktrees (`workspace: "share"`).
2. Every worker PR/commit MUST report:
   - Exact theorem/premise discharged or Rust invariant enforced
   - Exact commands run and pass status (`spec`, `policy-proof`, `decision-contract`, `tdfa-theory`, `cargo test -p gate-codegen`, `emitter.sh`)
   - Delta in Rust LoC and Lean LoC (target: shrink or hold Lean LoC steady while tightening Rust types)
3. **Escalation rule:** If a Lean proof stalls for >4 compiler iterations on an Aeneas-extracted function, stop adding tactics and inspect the Rust helper against Section 5 — usually reshaping a loop, `Copy` atom, or helper boundary solves it in 10 lines instead of 200 lines of tactic proof.
