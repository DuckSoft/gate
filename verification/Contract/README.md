# The Nix to Rust decision contract

**Every successful build of a Nix-valid configuration must preserve its
routing and access decisions.** Gate may reject a configuration during
compilation. Once compilation succeeds, every required observation of
that program must agree with the source.

The full production theorem is **open**. The IAP generator now has a
[separate universal proof](../aeneas/IAP/EmitterProof.lean). [`CodegenCorrect` and `Universal`](Compiler.lean)
state the goal, and [`Framework.lean`](Framework.lean) (summarized in
[`verification/ARCHITECTURE.md`](../ARCHITECTURE.md)) fixes the merged compiler
module boundaries, policy shorthand adapters, paired host route records, and
translation-validated routing optimization stages. The [completed proofs](#completed-proofs)
cover parts of the generator and the relationship between the two domains.

## 1. The Nix contract

[`NixValid`](Input.lean) describes the decision-bearing part of a
configuration after module merging and before [the renderer](../../nix/render.nix)
replaces names with indices. The projection keeps the order of hosts,
providers, fields and policy declarations. Each host has a default access
policy, literal locations followed by ordered patterns, and table hints.
A route retains its optional policy override, exclusions, original key or
pattern, replacement string and action.

The Nix contract checks names, scopes, planned claim fields, references,
location layout and effective access. Protected routes on a host share an
identity source. Every `all` or `any` has a first child. The depth and
node limits apply before folding. Regexes remain strings. No Rust parser,
automaton, compiler result or proof certificate enters this contract.

The frontend obligation is to show that each configuration exported by
Nix satisfies `NixValid` under this projection. Other settings such as
listeners stay in the full build input. Two configurations with the same
decision rules can produce different `site.rs` files.

## 2. The Rust restriction

[`RustAccepted`](Rust.lean) adds two success conditions to `NixValid`.
For a fixed build context, generation produces the exact bytes of
`site.rs`, `selectors.rs` and `policies.rs` together. The target compiler
then accepts those same files and returns a program.

```text
RustAccepted(c, files, program) =
    NixValid(project(c))
    ∧ codegen(c) = ok(files)
    ∧ rustc(files) = ok(program)
```

[`accepted_iff`](Rust.lean) proves that hiding the intermediate files
gives exactly `NixValid(project(c)) ∧ build(c) = ok(program)`.
A failure in either stage excludes the build. This restriction uses the
actual compiler checks, so it needs no second implementation of their
limits. It makes no claim that every Nix-valid input will build.

For example, Nix can render [a pattern containing a word boundary](../../tests/build-failure.nix)
that Gate rejects in its build script. A very long exact location can
also exceed the state budget. [`Budget.lean`](Budget.lean) studies that
limit independently. Neither failure supplies a program to verify.

## 3. What must be proved

Fix the projection, independent regex and replacement semantics, build
pipeline and program semantics before quantifying over configurations.
The [compiler obligation](Compiler.lean) is

```text
for every configuration c, files f and program p
    if RustAccepted(c, f, p) then
        the source interpretation is defined for every declared pattern
        and for every policy ID, client ID and snapshot, the predicate agrees
        and for every host and canonical path, the selector agrees
        and for every host, context and raw path, the request decision agrees
```

A missing source interpretation for an accepted regex leaves a proof
obligation. It cannot exclude the configuration. `ReadPattern` is still
a parameter. The target receives only the compiled program and request
inputs. A trap or missing output fails the agreement requirement. A miss
or refusal has its own result. Selector equality includes the winning
route ID and ordered optional capture spans even if access is later denied.

The contract covers ordinary dispatch on a bound host. It ends when
Gate decides whether to permit the selected action with those spans.
The trust boundary includes the real renderer, build script and toolchain
used to instantiate `Build`. A successful comparison against an example
or a filtered set of outputs cannot stand in for that instantiation.

## Completed proofs

| Result | Quantified inputs and conclusion |
| --- | --- |
| [`accepted_iff`](Rust.lean) and [`codegen_iff`](Compiler.lean) | The two-stage restriction covers every successful composed build on the Nix domain. Stating correctness with explicit files or just the final program is equivalent. |
| [`combine`](Compiler.lean) | The Nix projection obligation and the compiler obligation together imply the end-to-end statement for every successful build. Both premises remain open for production. |
| [`resolve_total` and `lower_total`](Link.lean) | Every declared selector resolves. An undeclared field in a short-circuited child is still invalid. |
| [`forward_gap` and `native_binding`](Link.lean) | Every position in every well-formed table retains its meaning, including external policies and provider indices. |
| [`access_binding`](Link.lean) | Mapping effective policy names to numeric IDs preserves the host's identity source across inherited policies and route overrides. |
| [`generate_dispatch`](Compiler.lean) | For every source host, using the generated Lean policy arms preserves the ordinary request decision with the specification's selector. |
| [`generate_total` and `named_oidc`](Predicate.lean) | The infix token generator prints the Lean reference module and its stack evaluator yields the named decision for all matching sessions. It handles changes of connective and all client IDs. |
| [`necessary` and `exact_location`](Budget.lean) | Every correct byte DFA with EOF output satisfies the prefix bound. An exact location of the form `/a…a` needs at least one more state than the number of copies of `a`. |
| [`expression_correct`](../aeneas/IAP/Expression.lean) | The extracted Rust generator resolves named leaves and emits correctly grouped predicates for every original n-ary selector, including singletons. |
| [`module_correct`](../aeneas/IAP/Dispatch.lean) | For every input representation, the extracted Rust generator terminates and emits exactly the reference module, including IDs, literals and default denial. |
| [`accepted_source` and `named_claims`](../aeneas/IAP/EmitterProof.lean) | Every accepted build in the typed model emits the token program's bytes. Its decisions agree with the named source for all subjects, verified documents and grants. |
| [`iap_correct` and `request`](../aeneas/IAP/EmitterProof.lean) | Under the explicit Rust subset assumption the predicate clause of `Correct` follows. The token result also composes with the reference selector. |
| [`follows` and `selection`](../aeneas/Tagged/HandoffProof.lean) | Local projections of decoded dispatch locations, successors, finishes and extracted commands preserve selection across any native/table handoffs. |
| [Packed cells](../aeneas/Tagged/PackedProof.lean) and [native arms](../aeneas/Tagged/NativeProof.lean) | Given local layout constraints, disjoint native ranges and a packed suffix select the same winner and captures on every canonical path. |
| [`identity_correct`, `early` and `enter`](../aeneas/Tagged/IdentityProof.lean) | Rust identity checks justify terminal shortcuts on graphic paths. A shortcut still applies the incoming transfer and reads the full length at EOF. |
| [`rendered_transfer` and `finish`](../aeneas/Tagged/RenderProof.lean) | For every operand slice the Rust writer prints the ordered assignment components for the proved transfer. Even-length finish operands produce the exact EOF expression. |
| [`lower_correct` and `every_path`](../aeneas/Tagged/MovesProof.lean) | For any operand slice the production TDFA traversal emits exactly the required parallel register updates. With the original transitions and EOF actions, this preserves execution on every path for all graphs within the register bound. |
| [`check_sound` and `all_paths`](../aeneas/Shared/SimulationProof.lean) | Every successful Rust control-map check preserves the edge-label trace and EOF output on every path of valid columns. |
| [`projection_correct` and `finish_correct`](../aeneas/Tagged/ProjectionProof.lean) | Every checked change of register layout preserves related banks through a transfer and gives equal results on all renamed EOF reads along checked paths. |
| [`scan_correct` and `winner_correct`](../aeneas/Frontend/PriorityProof.lean) | The Rust EOF scan returns the minimum-rank eligible rule given the stable permutation, original IDs and the NFA marks up to the first eligible rule. |
| [`closure_correct`](../aeneas/Frontend/ClosureProof.lean) | For a fresh visit epoch, successful Rust closure returns the exact set reachable without consuming a byte, without duplicates, for any anchor flags. |
| [`transition_correct`](../aeneas/Frontend/ClosureProof.lean) | The Rust destination scan and closure follow exactly one matching byte edge and any number of unconditional edges. |
| [`reachable` and `eof`](../aeneas/Frontend/SubsetProof.lean) | Local edge constraints and activity summaries suffice for the pruning and EOF invariants on any retained execution of the kernels. |
| [`class_move`](../aeneas/Frontend/SubsetProof.lean) and [`walk`](../aeneas/Frontend/TableProof.lean) | Equal keys over all graph masks give equal moves. One table with local kernel calls for each cell supplies the retained run and correct start flag on every input. |
| [`summary_correct` and `retain_correct`](../aeneas/Frontend/ActivityProof.lean) | Given the node roles and a zeroed buffer covering each rank, the extracted activity scan computes the flags and the Rust filter implements the cut. |
| [`invariant` and `pruned_winner`](../aeneas/Frontend/PruningProof.lean) | For closed steps with sticky markers, isolated rules and anchored exclusions, the Rust pruning decisions preserve the winner through arbitrarily many cuts. The unpruned NFA must still recognize each rule. |
| [`ranges_correct`](../aeneas/Shared/RangeProof.lean) | Expanding the inclusive Rust match patterns recovers the exact input sequence of byte keys. |
| [`compile_correct`](../TDFA/Bank.lean) | For every numbered regex program, requested endpoint vector and path, the implicit symbolic TDFA returns the same projected capture bank as the independent backtracking search. |
| [`represents`](../TDFA/Materialize.lean) | Local tracker equations, the underlying DFA winner and well-paired group slots suffice to derive the materialized graph's route and capture result. |
| [`old_correct`](../aeneas/Tagged/SlotsProof.lean) | The extracted Rust generator reads each pending thread and saved match from its assigned range of registers on every representable layout. |
| [`minimized`, `projected` and `request`](../aeneas/Frontend/DfaProof.lean) | Given the local subset row layout, successful Rust map checks preserve the specified winner through minimization and tagged projection. The minimized result composes with implicit captures and IAP. |
| [`Reduces.preserves` and `request`](../aeneas/Tagged/ReductionProof.lean) | Compose checked projections and control quotients with materialization, sparse move lowering and IAP. The result covers every canonical path under the local layout and builder obligations. |
| [`Build.select` and `request`](../aeneas/Tagged/TaggedProof.lean) | Local subset and tracker obligations plus successful map checks yield the decoded materialized selection and IAP decision on every canonical path, before register optimization. |
| [`Template.groups_nodup`, `no_dollar_groups`, `groups_eq_dedup`](Template.lean) & [`TemplateProof.parse_correct`](../aeneas/Shared/TemplateProof.lean) | Pure `$`-interpolation specification and Aeneas extraction proof for `gate-codegen/src/interpolate.rs`, proving exact agreement of merged pieces and deduplicated capture group slots and connecting directly into [`GroupSlots.from_parse`](../aeneas/Tagged/GroupSlots.lean). |
| [`Pattern.compileProgram`, `Pattern.read`](Pattern.lean) & [`PatternPairing`, `PatternRecognize`, `LoweringProof`](../aeneas/Frontend/LoweringProof.lean) | Independent `CoreExpr` → 7-instruction bytecode compiler (1-to-1 with `Spec.Regex.Inst`) and concrete `ReadPattern` discharging the abstract pattern parameter in [`Producer.FullLocal`](../aeneas/Compose/Producer.lean); universally proves capture pairing (`compile_paired`), anchoring (`compile_anchored`), recognition equivalence (`compile_recognizes`, `HostProof.MainCall.direct`), Aeneas extraction equivalence (`LoweringProof`), and 1-to-1 [`ProgramTracker`](../aeneas/Tagged/ProgramTracker.lean). |
| [`DriverCheckProof`](../aeneas/Frontend/DriverCheckProof.lean) & [`HostCheckProof`](../aeneas/Tagged/HostCheckProof.lean) | Compile-time pure slice validators (`check_sorted_set`, `contains_sorted`, `check_rank_order`, `check_roles`, `check_classes`, `check_live`, `is_terminal`, `max_count`, `check_partition`, `check_row`, `check_addresses`, `check_groups`) wired fail-closed across host builders (zero runtime overhead; 23 audited theorems) discharging sorting, role edges, byte classes, liveness/seek alignment, terminal shortcuts, register bank maxima, prefix partition closure, packed readback/addresses, and native byte-range grouping without modeling `HashMap`/`BTreeMap` internals. |
| [`PathProof`](../aeneas/Shared/PathProof.lean), [`BoundsProof`](../aeneas/Shared/BoundsProof.lean) & [`DaemonBoundary`](../aeneas/Compose/DaemonBoundary.lean) | Exact soundness and completeness (`canon_bytes_eq`, `canon_bytes_canonical`) of the extracted daemon path canonicalizer (`src/routing/path.rs::canon_bytes`) against Tier-0 `Spec.Path.canon`, exact iff proofs of daemon span/route-ID/group-slot guards (`src/routing/bounds.rs`), and composition with `MachineRequest.fullRequests` and `Producer.fullUniversal` (`request_with_extracted_path`, `selector_guards`, `compiled_program`). |
| [`selection` and `request`](../aeneas/Frontend/RouteProof.lean) | Given the NFA invariants for each rule, combine the extracted scan, implicit tagged machine and actual IAP source for the same typed input. |

The [Rust policy compiler](../../gate-codegen/src/policy/mod.rs) separates
resolution from emission. [`resolve::all`](../../gate-codegen/src/policy/resolve.rs)
binds provider and field names once into typed `ResolvedPolicy` trees
(`PolicyId`, `ProviderId`, `ClaimSlot`, `ResolvedExpr`), which feed both the
diagnostic tape and [`emitter::module`](../../gate-codegen/src/policy/emitter.rs).
Both stages are extracted and verified through Aeneas (`resolve_all_correct`
and `emit_module_correct` composed into `module_correct`). The validator and
comparison tape may reject inputs but cannot rewrite them. The
[typed projection](../aeneas/IAP/Marshal.lean) constructs the two input
slices from the named configuration, checking Rust representation sizes.
Nothing in this process asks whether a generated answer is correct.

[Parse.roundtrip](Parse.lean) reads the complete UTF-8 file back into
tokenized match arms, including the empty module. Its [literal reader](Literal.lean)
consumes decimal indices and escaped strings without consuming any following
delimiter. [accepted_bytes](../aeneas/IAP/EmitterProof.lean) starts with the bytes
produced by the extracted emitter and evaluates them using only the policy ID,
provider ID and snapshot. The reader is defined for the emitted fragment.
Its behavior on other Rust source is unspecified. The proof needs no
comparison against the file from a particular build.

[Predicate.trace_emit](Predicate.lean) proves the order and multiplicity of
claim reads in the short-circuit token semantics. The reader consumes a
skipped group to balance parentheses without consulting its claims.
[accepted_calls](../aeneas/IAP/EmitterProof.lean) extends this to the whole
policy file. A wrong provider, an external policy, an unknown index and a
login-only arm all read zero claims. The result concerns source evaluation.
It makes no prediction about timing or memory accesses after optimization.
[The extraction notes](../aeneas/README.md) describe the trusted
standard-library operations and build glue.

[Runtime.accepted](../aeneas/IAP/Runtime.lean) connects that read trace
to the actual extracted `Snapshot` methods. It quantifies over all Rust
policy and client indices and all modeled snapshots. `Runtime.claims`
relates the result to named claims when the session represents the
specified subject and documents. Neither theorem needs routing traces.

## Joining the two selector backends

The main entry point is [Producer](../aeneas/Compose/Producer.lean).
The quantified implication has the following shape.

```text
Nix exports satisfy NixValid
  + the site adapter and host compiler satisfy Local
  + compiled execution satisfies Implements
  → every successful build preserves every required observation
```

These premises apply uniformly across configurations. In particular,
`Local.host` concerns the inputs and outputs of one compiler callback.
It quantifies over neither requests nor expected winners. It must account
for patterns on *every* route, including unreachable routes.

| Theorem | What it establishes |
| --- | --- |
| [Producer.trace](../aeneas/Compose/Producer.lean) | A successful extracted stream and the local obligations determine all ordered host calls, the complete selector module and pattern coverage. |
| [FilesProof.domain](../aeneas/Compose/FilesProof.lean) | Retaining the exact files for interpretation accepts exactly the original successful builds. Failure to read an emitted file cannot silently discard a configuration. |
| [`Producer.source`](../aeneas/Compose/Producer.lean) / [`siteSource`](../aeneas/Compose/Producer.lean) / [`fullSource`](../aeneas/Compose/Producer.lean) | Given `Local` (or concrete `SiteLocal` / `FullLocal` with `SiteText.read` and `Pattern.read`), interpreting the emitted files preserves predicate results, route IDs, capture spans and request outcomes. |
| [`Producer.requests`](../aeneas/Compose/Producer.lean) / [`siteRequests`](../aeneas/Compose/Producer.lean) / [`fullRequests`](../aeneas/Compose/Producer.lean) | For every session context that fits its Rust representation, the request interpreter also uses machine IDs and the extracted snapshot methods. |
| [`Producer.universal`](../aeneas/Compose/Producer.lean) / [`siteUniversal`](../aeneas/Compose/Producer.lean) / [`fullUniversal`](../aeneas/Compose/Producer.lean) | Adding the frontend and backend premises gives the compiled-program statement for all exports. |

[Metadata.decode_render](Metadata.lean) resolves inherited access, public
routes, interleaved external policies and provider schemas.
[`SiteText.roundtrip` and `SiteText.decode_roundtrip`](SiteText.lean)
concretely instantiate `SiteReader Unit` by reusing [`Contract.Literal`](Literal.lean)
over the single-source-of-truth `ROUTE_POLICIES` / `POLICY_PROVIDERS` /
`PROVIDER_SCHEMAS` header emitted by [`nix/render.nix`](../../nix/render.nix)
and referenced directly by `SITE` (independently differentially checked by
[`SiteCheck.lean`](SiteCheck.lean)). The [selector reader](../aeneas/Compose/ModuleText.lean)
parses the complete selector module, including host dispatch indices and plan literals.

[`MachineRequest.requests` and `MachineRequest.siteRequests`](../aeneas/Compose/MachineRequest.lean) specialize the
request result to machine-sized capture offsets, provided a successful
canonicalization fits a Rust slice. It uses the extracted snapshot
methods. This is a source-level result. The compiled-program theorem
separately requires `Implements` for the three observations.

The [plain](../aeneas/Plain/PlainEmitProof.lean) and
[tagged](../aeneas/Tagged/TaggedProof.lean) builders share
[recognition evidence](../aeneas/Frontend/RouteProof.lean). Both native branches
and packed handoffs have source readers. [FiniteProof](../aeneas/Emit/FiniteProof.lean)
bounds the tagged register bank and cursor, including the original EOF
offset after an early return. Its `usize` theorem specializes to paths
that fit a Rust slice.

## Remaining proof work

1. **Nix export and `build.rs` wiring.** [`SiteText.lean`](SiteText.lean) now
   discharges the `SiteReader` parameter over the single-source-of-truth `site.rs`
   decision-table header (`Producer.SiteLocal`, differentially checked by
   [`SiteCheck.lean`](SiteCheck.lean)). What remains at this boundary is the
   Nix module's own projection soundness (`exports → NixValid`) and confirming
   that `build.rs` forwards `SITE.hosts` unchanged to the extracted functions.
2. **Pattern and template lowering.** [`Contract.Template`](Template.lean) +
   [`TemplateProof`](../aeneas/Shared/TemplateProof.lean) and [`Contract.Pattern`](Pattern.lean) +
   [`LoweringProof`](../aeneas/Frontend/LoweringProof.lean) +
   [`ProgramTracker`](../aeneas/Tagged/ProgramTracker.lean) now concretely
   instantiate `ReadPattern` (`Producer.FullLocal`) from the unified `CoreExpr`
   IR and 7-instruction bytecode compiled by [`regex_ir.rs`](../../gate-codegen/src/regex_ir.rs)
   and parsed by [`interpolate.rs`](../../gate-codegen/src/interpolate.rs).
   Only the `regex_syntax::hir::Hir → CoreExpr` AST parser (`hir.rs`) remains
   abstract as `Pattern.Frontend`. Applying a replacement to an HTTP action
   remains outside the decision contract.
3. **Host compiler.** [`DriverCheckProof`](../aeneas/Frontend/DriverCheckProof.lean)
   and [`HostCheckProof`](../aeneas/Tagged/HostCheckProof.lean) now validate the
   outputs of sorting, role assignment, byte-class partitioning, reverse
   liveness propagation, terminal detection, bank maxima, prefix partitioning,
   packed table readback/addressing, and native byte-range grouping at compile
   time via pure slice validators wired fail-closed across the host builders.
   What remains at the host driver boundary is connecting the imperative
   per-host `compile_host` control flow (subset interning map trace, tracker
   orchestration, and stage sequencing) into a single extracted Lean function
   producing `Producer.FullLocal.host`.
4. **Target execution & irreducible TCB.** [`PathProof`](../aeneas/Shared/PathProof.lean),
   [`BoundsProof`](../aeneas/Shared/BoundsProof.lean), [`ReaderProof`](../aeneas/IAP/ReaderProof.lean),
   and [`DaemonBoundary`](../aeneas/Compose/DaemonBoundary.lean) now verify the
   daemon's path canonicalizer, capture-span/route-ID/group-slot runtime guards,
   and policy `Snapshot` methods directly from production `src/routing/{path,bounds}.rs`
   and `src/policy.rs`, paired with compile-time `SITE.hosts.len() == SELECTORS.len()`
   and `build.rs` index checks. What remains at the backend boundary is the
   irreducible toolchain TCB abstracted by [`FilesProof.Implements`](../aeneas/Compose/FilesProof.lean):
   `rustc`, LLVM, Charon/Aeneas + its 5 stdlib external models, Linux/hardware,
   and Pingora/TLS/OIDC transport outside `Spec.Dispatch.decidePath`
   (see the full audit table in [`ARCHITECTURE.md`](../ARCHITECTURE.md#verified-components-vs-irreducible-trusted-computing-base-tcb-audit)).

The universal claim is conditional on these obligations. No property of
a particular production site can discharge them for all configurations.

## Manual replay

```sh
nix build --no-link -L .#decision-contract
CHARON_TOOLCHAIN_IS_IN_PATH=1 ./verification/aeneas/emitter.sh
```

The second command needs the [Aeneas environment](../aeneas/README.md).
The contract, the extraction and the optional machine comparison do not
run in Gate CI.
