# The Nix to Rust decision contract

**Every successful build of a Nix-valid configuration must preserve its
routing and access decisions.** Gate may reject a configuration during
compilation. Once compilation succeeds, every required observation of
that program must agree with the source.

The full production theorem is **open**. The IAP generator now has a
[separate universal proof](../aeneas/EmitterProof.lean). [`CodegenCorrect` and `Universal`](Compiler.lean)
state the goal. The [completed proofs](#completed-proofs) cover parts of
the generator and the relationship between the two domains.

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
| [`accepted_source` and `named_claims`](../aeneas/EmitterProof.lean) | Every accepted build in the typed model emits the token program's bytes. Its decisions agree with the named source for all subjects, verified documents and grants. |
| [`iap_correct` and `request`](../aeneas/EmitterProof.lean) | Under the explicit Rust subset assumption the predicate clause of `Correct` follows. The token result also composes with the reference selector. |
| [`follows` and `selection`](../aeneas/HandoffProof.lean) | Local projections of decoded dispatch locations, successors, finishes and extracted commands preserve selection across any native/table handoffs. |
| [Packed cells](../aeneas/PackedProof.lean) and [native arms](../aeneas/NativeProof.lean) | Given local layout constraints, disjoint native ranges and a packed suffix select the same winner and captures on every canonical path. |
| [`identity_correct`, `early` and `enter`](../aeneas/IdentityProof.lean) | Rust identity checks justify terminal shortcuts on graphic paths. A shortcut still applies the incoming transfer and reads the full length at EOF. |
| [`rendered_transfer` and `finish`](../aeneas/RenderProof.lean) | For every operand slice the Rust writer prints the ordered assignment components for the proved transfer. Even-length finish operands produce the exact EOF expression. |
| [`lower_correct` and `every_path`](../aeneas/MovesProof.lean) | For any operand slice the production TDFA traversal emits exactly the required parallel register updates. With the original transitions and EOF actions, this preserves execution on every path for all graphs within the register bound. |
| [`check_sound` and `all_paths`](../aeneas/SimulationProof.lean) | Every successful Rust control-map check preserves the edge-label trace and EOF output on every path of valid columns. |
| [`projection_correct` and `finish_correct`](../aeneas/ProjectionProof.lean) | Every checked change of register layout preserves related banks through a transfer and gives equal results on all renamed EOF reads along checked paths. |
| [`scan_correct` and `winner_correct`](../aeneas/PriorityProof.lean) | The Rust EOF scan returns the minimum-rank eligible rule given the stable permutation, original IDs and the NFA marks up to the first eligible rule. |
| [`closure_correct`](../aeneas/ClosureProof.lean) | For a fresh visit epoch, successful Rust closure returns the exact set reachable without consuming a byte, without duplicates, for any anchor flags. |
| [`transition_correct`](../aeneas/ClosureProof.lean) | The Rust destination scan and closure follow exactly one matching byte edge and any number of unconditional edges. |
| [`reachable` and `eof`](../aeneas/SubsetProof.lean) | Local edge constraints and activity summaries suffice for the pruning and EOF invariants on any retained execution of the kernels. |
| [`class_move`](../aeneas/SubsetProof.lean) and [`walk`](../aeneas/TableProof.lean) | Equal keys over all graph masks give equal moves. One table with local kernel calls for each cell supplies the retained run and correct start flag on every input. |
| [`summary_correct` and `retain_correct`](../aeneas/ActivityProof.lean) | Given the node roles and a zeroed buffer covering each rank, the extracted activity scan computes the flags and the Rust filter implements the cut. |
| [`invariant` and `pruned_winner`](../aeneas/PruningProof.lean) | For closed steps with sticky markers, isolated rules and anchored exclusions, the Rust pruning decisions preserve the winner through arbitrarily many cuts. The unpruned NFA must still recognize each rule. |
| [`ranges_correct`](../aeneas/RangeProof.lean) | Expanding the inclusive Rust match patterns recovers the exact input sequence of byte keys. |
| [`compile_correct`](../TDFA/Bank.lean) | For every numbered regex program, requested endpoint vector and path, the implicit symbolic TDFA returns the same projected capture bank as the independent backtracking search. |
| [`represents`](../TDFA/Materialize.lean) | Local tracker equations, the underlying DFA winner and well-paired group slots suffice to derive the materialized graph's route and capture result. |
| [`old_correct`](../aeneas/SlotsProof.lean) | The extracted Rust generator reads each pending thread and saved match from its assigned range of registers on every representable layout. |
| [`minimized`, `projected` and `request`](../aeneas/DfaProof.lean) | Given the local subset row layout, successful Rust map checks preserve the specified winner through minimization and tagged projection. The minimized result composes with implicit captures and IAP. |
| [`Reduces.preserves` and `request`](../aeneas/ReductionProof.lean) | Compose checked projections and control quotients with materialization, sparse move lowering and IAP. The result covers every canonical path under the local layout and builder obligations. |
| [`Build.select` and `request`](../aeneas/TaggedProof.lean) | Local subset and tracker obligations plus successful map checks yield the decoded materialized selection and IAP decision on every canonical path, before register optimization. |
| [`selection` and `request`](../aeneas/RouteProof.lean) | Given the NFA invariants for each rule, combine the extracted scan, implicit tagged machine and actual IAP source for the same typed input. |

The [Rust generator](../../gate-codegen/src/policy/emitter.rs) takes
unresolved declarations directly. It performs provider and field lookup,
traverses the selectors and prints the whole module. The validator and
comparison tape may reject inputs but cannot rewrite them. The
[typed projection](../aeneas/IAP/Marshal.lean) constructs the two input
slices from the named configuration, checking Rust representation sizes.
Nothing in this process asks whether a generated answer is correct.

[Parse.roundtrip](Parse.lean) reads the complete UTF-8 file back into
tokenized match arms, including the empty module. Its [literal reader](Literal.lean)
consumes decimal indices and escaped strings without consuming any following
delimiter. [accepted_bytes](../aeneas/EmitterProof.lean) starts with the bytes
produced by the extracted emitter and evaluates them using only the policy ID,
provider ID and snapshot. The reader is defined for the emitted fragment.
Its behavior on other Rust source is unspecified. The proof needs no
comparison against the file from a particular build.

[Predicate.trace_emit](Predicate.lean) proves the order and multiplicity of
claim reads in the short-circuit token semantics. The reader consumes a
skipped group to balance parentheses without consulting its claims.
[accepted_calls](../aeneas/EmitterProof.lean) extends this to the whole
policy file. A wrong provider, an external policy, an unknown index and a
login-only arm all read zero claims. The result concerns source evaluation.
It makes no prediction about timing or memory accesses after optimization.
[The extraction notes](../aeneas/README.md) describe the trusted
standard-library operations and build glue.

The TDFA proof extracts [the loop](../../gate-codegen/src/tagged/moves.rs)
that chooses which assignments both Rust backends emit. It records the
calls to the writer and interprets them as a simultaneous assignment.
The separate render proof covers the tuple fragments. The physical
register array and bounded position arithmetic remain open.

## Joining the two selector backends

[`DecisionProof.compiler`](../aeneas/DecisionProof.lean) reduces
`CodegenCorrect` to `RustMatch` and a lowering obligation for **every**
successful build. For each host, the builder must supply the following.

- A definition for every source pattern and its requested captures.
- A [plain](../aeneas/PlainEmitProof.lean) or
  [tagged](../aeneas/NativeProof.lean) selector with its local graph,
  optimization and emission invariants.
- The access index and action for each route, and the provider and schema
  for each native policy, in the original declaration order.

[Metadata.decode_render](Metadata.lean) proves that reading the generated
indices gives the specified bindings for every valid input. It includes
inherited access, public routes, external policies interleaved with native
ones, and provider schema lookup. The remaining table obligation concerns
the ordered lists emitted by Nix and read from the program. It does not
assume the result of resolving any request.

The conclusion quantifies over all paths and contexts. It includes
the selector even when access is denied, as well as the final decision
on raw input. No example configuration or expected decision is supplied.
The lowering obligation still needs a proof from the real generator.
The decoder also needs a link to execution of the emitted Rust.

## Remaining proof work

1. Fix the Nix projection and prove that exports satisfy `NixValid`.
   Fix the independent regex and replacement semantics and show that
   they cover every successful build, including unused patterns.
2. Relate the real Nix renderer and host build glue to the typed IAP
   projection and the string adapter. Discharge `RustMatch` for the
   generated subset and the live claim reader, or explicitly trust that
   backend when applying the execution theorem.
3. Prove that raw DFA construction supplies the per-rule languages,
   local edge constraints, node layout and blank activity buffers required by
   `RouteProof.Boundary`. Show that the collected masks cover the graph
   and that subset interning implements the local cell construction.
   Supply predecessor and seed coverage for the [extracted backward
   propagation](../aeneas/LiveSetProof.lean). Relate the Rust priority stack,
   interval grouping
   and row interning to the implicit tagged machine. Link the optimization
   checks and native, packed and mixed emitters to that machine. The
   [per-machine checker](../TDFA/README.md) is a separate diagnostic.
4. Connect the files to actual Rust execution, including integer widths,
   host and action bindings, claim readers and denial behavior. Bind the
   abstract frontend, generator and execution parameters to the actual
   implementations. Keep trusted compiler and extraction tools explicit.

## Manual replay

```sh
nix build --no-link -L .#decision-contract
CHARON_TOOLCHAIN_IS_IN_PATH=1 ./verification/aeneas/emitter.sh
```

The second command needs the [Aeneas environment](../aeneas/README.md).
The contract, the extraction and the optional machine comparison do not
run in Gate CI.
