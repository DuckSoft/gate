# Rust extraction with Aeneas

Start at [Producer.universal](Compose/Producer.lean) for the full statement,
[the architecture & swarm handoff](../ARCHITECTURE.md) for the layer map, and
[the contract](../Contract/README.md#remaining-proof-work) for its open
premises. The 162 proof modules are organized into a strict 7-layer acyclic
directory DAG enforced at compile time by [`emitter.sh`](emitter.sh):

| Layer | Directory | Modules | Responsibility |
| --- | --- | ---: | --- |
| 0 | `Shared/` | 12 | Common Aeneas helpers (`Writer`, `TemplateProof`, `PathProof`, `BoundsProof`, `WalkVec`, `SimulationProof`, `Plan*`, `ModuleProof`, `ArrayProof`, `RangeProof`) |
| 1 | `IAP/` | 9 | Policy single-pass resolver (`resolve::all`), typed emitter (`emitter::module`), and runtime `Snapshot` reader |
| 2 | `Frontend/` | 45 | Unified `CoreExpr` → bytecode (`PatternPairing`, `PatternRecognize`, `LoweringProof`), Thompson NFA, closure, priority, pruning, subset DFA, host recognition, plain/liveness boundary, compile-time driver validators (`DriverCheckProof`) |
| 3 | `Tagged/` | 37 | 1-to-1 `ProgramTracker`, `GroupSlots`, shared `GraphModel`, tagged walk, interval/reuse allocation, move lowering, whole-graph projection & quotient validators (`ReductionProof`), packed & native dispatch tables, host emission validators (`HostCheckProof`) |
| 4 | `Plain/` | 11 | Capture-free (plain) DFA layout, column scanning, row cells, and placement |
| 5 | `Emit/` | 35 | Rust source printers, lex/parse roundtrips, finite register-machine execution, and graph validation |
| 6 | `Compose/` | 13 | End-to-end host/module/stream/file composition, runtime reader bridge, universal `Producer` (`FullLocal`) / `MachineRequest` theorems, and daemon call-site / TCB boundary (`DaemonBoundary`) |

The following sections explain the individual proof layers.
Several intermediate lemmas take evidence that a later layer derives.

| Boundary | Main result |
| --- | --- |
| Printed policy and session reader | [Runtime.accepted](IAP/Runtime.lean) proves the decision and short-circuit read trace for every modeled snapshot. |
| Ordered hosts and complete files | [Producer.source](Compose/Producer.lean) connects the extracted stream and source readers under the site and per-host compiler obligations. |
| Ordinary request | [Producer.requests](Compose/Producer.lean) uses the same policy and selector files for all representable sessions and all request paths. |
| Machine-sized offsets | [MachineRequest.requests](Compose/MachineRequest.lean) specializes tagged execution to the target word size and uses the extracted snapshot methods. |
| Executable | [FilesProof.Implements](Compose/FilesProof.lean) states the independent backend obligation. It is a premise of the binary theorem. |

## The production IAP generator

[Gate's build script](../../build.rs) calls [`policy::generate`](../../gate-codegen/src/policy/mod.rs).
It validates the declarations, resolves providers and claim slots once via
[`resolve::all`](../../gate-codegen/src/policy/resolve.rs) into typed
[`ResolvedPolicy`](../../gate-codegen/src/policy/resolved.rs) values (which
also feed the diagnostic comparison tape in
[`tape.rs`](../../gate-codegen/src/policy/tape.rs)), and prints the Rust module
from that typed IR via [`emitter::module`](../../gate-codegen/src/policy/emitter.rs).
Both `resolve::all` and `emitter::module` are extracted through Aeneas and
verified against the independent **named** Lean specification
[`Contract.generate`](../Contract/Predicate.lean). The validator can fail the
build; it cannot rewrite the resolved IR or substitute any generated Rust source.

The [proof](IAP/EmitterProof.lean) quantifies over **all** Nix-valid inputs
in the decision contract. For each successful build in the model it proves

```text
files.policies = UTF8(print(token program))
run(token program, policy ID, provider ID, snapshot)
    = some(reference decision)
```

The equality covers the complete file, including the empty module, the
`Claims` trait and the final denial. The second line includes unknown
IDs, a different provider, login-only rules and the gaps occupied by
forward authentication. The program comes from the independent
[token semantics](../Contract/Predicate.lean). No expected source file
or per-configuration certificate is an input to the proof.

| Part | What Lean checks |
| --- | --- |
| [Input conversion](IAP/Marshal.lean) | Construct typed Rust arguments in declaration order, counting all policies before omitting external ones. Check that Rust lengths and IDs fit. Preserve the original n-ary selectors. |
| [Writer](Shared/Writer.lean) | Decode UTF-8 constants and prove the extracted character loop spells every quoted literal correctly. |
| [Lookup](IAP/Lookup.lean) | Prove that both extracted name searches terminate at the first matching index and that every slice read and increment is in range. |
| [Expressions](IAP/Expression.lean) | Resolve groups, subjects and named fields. Preserve order, singleton operators and grouping when `all` and `any` alternate. |
| [Dispatch](IAP/Dispatch.lean) | Generate every arm under its original policy ID with the right provider, then prove equality of the whole module for any representation of the named input. |
| [Composition](IAP/EmitterProof.lean) | Connect that module to the two-stage build contract, named claim evidence and the ordinary request decision with the specification's route selector. |

### Reading the theorems

- `policy_module` applies directly to the extracted Rust function. Its
  premise `ABI` relates the raw declarations to the named source. It
  contains no resolved slots or output. The proof establishes successful
  emission even before asking whether rustc will accept the file.
- `accepted_source` uses the typed input conversion, so the caller supplies
  only [`RustAccepted`](../Contract/Rust.lean). The other build steps and
  validation may reject the configuration but cannot substitute a different
  policy file. `named_claims` specializes the result to any verified subject,
  ID token and UserInfo document, and original and current scope grants.
- `accepted_bytes` gives the [source reader](../Contract/Parse.lean) only
  the emitted UTF-8 bytes. It recovers the tokens and proves the decision
  for every ID pair and snapshot. The reader has no access to Nix or the
  selector tree. Its round trip covers the grammar produced by Gate.
- `iap_correct` proves the predicate clause of
  [`Correct`](../Contract/Compiler.lean) under `RustMatch`. This explicit
  backend assumption says that compiling and including a file in this Rust
  subset implements its token semantics with pure, total claim reads.
  Only the Boolean result is observable at this boundary.
- `accepted_calls` proves the sequence of claim reads in the source token
  semantics, including skipped branches and nested parentheses. It does
  not count memory loads performed by optimized code.

[ReaderProof](IAP/ReaderProof.lean) extracts the two production `Snapshot`
methods from [src/policy.rs](../../src/policy.rs). It uses the empty
policy module to provide the generated trait for Rust type checking.
The proofs quantify over arbitrary snapshots, strings, slot indices and
sequences of method calls. Missing slots read as empty lists. No theorem
uses the empty module's `decide` implementation. [Runtime](IAP/Runtime.lean) connects the
parsed match to those methods in the source interpreter.

[Reader/FunsExternal.lean](Reader/FunsExternal.lean) supplies executable
models for the three external Rust library operations. It compares valid
UTF-8 strings and runs the iterator callback until its first success,
threading the callback state and cursor. The proof trusts these library
models, Charon and Aeneas extraction, the correspondence between
Nix evaluation and the typed input conversion, and the small `String`
adapter for UTF-8 iteration, equality, scalar values, appends, decimal
formatting and Unicode escapes. It assumes the build passes the original
inputs and writes the returned source unchanged. Constructing the live session,
compiling the emitted code and running it in the daemon remain outside
the proof. Resource exhaustion and OIDC
protocol validation are outside this model.

## Routing

[`RouteProof.request`](Frontend/RouteProof.lean) uses the extracted byte scan,
worklist, pruning decisions, priority scan, the [implicit tagged machine](../TDFA/Bank.lean) and the IAP
program emitted for the same input. Its `Boundary` premise includes per-rule
recognition, local graph invariants, node layout and the local
construction of each row of one path-independent subset table. The theorem determines the winning rule, captures and decision.
The module wrapper is verified separately.

[ModuleProof](Shared/ModuleProof.lean) extracts the wrapper and dispatch table
writer used by [build.rs](../../build.rs). Given the ordered calls for
the hosts, `exact_source` determines the entire module. `exported`
recovers each body at its recorded UTF-8 byte range, including the plain
adapter when present. This uses the string append, decimal and byte
length adapters. Bodies and template plans enter as raw fragments.

[LinkProof](Compose/LinkProof.lean) reduces `Linked` to these calls, the source
files and local fragment obligations. Its `compiler` theorem quantifies
over every accepted configuration. The independent `Backend` contract
connects parsed modules to the Rust decoder. It is a premise alongside
`RustMatch` for IAP. [FilesProof](Compose/FilesProof.lean) supplies the fragment
readers. [Producer](Compose/Producer.lean) derives the stream and plan syntax
from site metadata and local builder evidence. Obtaining that evidence
from all successful host compilations remains open.

### Priority and exclusions

[`scan_correct`](Frontend/PriorityProof.lean) interprets the
[EOF scan](../../gate-codegen/src/priority.rs) on every slice of rules
and every set of active NFA nodes. `winner_correct` connects its answer
to the independent minimum-rank definition. The static sort uses the
encoded prefix length. The specification uses the distance from that
length to the length of the input. These orderings agree on eligible
rules, with the original route ID breaking ties.

[RankProof](Frontend/RankProof.lean) computes the permutation using a stable sort of
the original IDs. It derives coverage, the tie order and consecutive
owner ranks from that sort and the size of the actual predicate slice.
[KeyProof](Frontend/KeyProof.lean) derives this order from the actual Rust keys
and the standard sorted-permutation contract.

The scan theorem's `Frontier` premise requires the acceptance and exclusion marks to give the right
eligibility bit through the first eligible rule. A pruned subset may have
discarded the marks of lower-priority rules.

### Anchored epsilon closure

[`closure_correct`](Frontend/ClosureProof.lean) proves that the extracted
[worklist](../../gate-codegen/src/closure.rs) returns each reachable node
exactly once. A path may follow unconditional edges, start edges at the
start and end edges at EOF. It cannot consume a byte. The theorem includes
arbitrary seeds, cycles, duplicate edges and simultaneous start and EOF.

Marking a node before adding it keeps the queue duplicate-free. Each
iteration preserves its processed prefix and adds only reachable nodes.
At exit every node has been processed, so induction on a path proves
completeness. Each successful call also leaves every mark at most equal
to the current epoch.

[EpochProof](Frontend/EpochProof.lean) derives freshness from zero initialization
and the history of calls. The extracted Rust increment either exceeds all
existing marks or clears the slice and starts at one after reaching the
maximum 32-bit value. This argument allows arbitrarily many traversals,
including repeated wraparound. The caller still has to connect the
successive buffers and preserve node membership through the final sort.

### Byte transitions and paths

[`transition_correct`](Frontend/ClosureProof.lean) combines the extracted nested
byte scan with the worklist. For any mask the result consists of nodes
reachable by a matching byte edge followed by zero or more unconditional
edges. Two different edges can lead to the same destination.

[`SubsetProof.Run`](Frontend/SubsetProof.lean) records the calls on the retained
subsets, from the initial closure through any number of pruning decisions.
`reachable` relates those calls to the mathematical unpruned graph.
`eof` handles the last closure separately, including the empty input.
Exclusions start at the beginning and have no end assertions. Any
exclusion marker reachable at EOF was therefore already reachable before
the final closure. Main expressions can still become eligible at EOF.

### Byte classes and the finite table

`class_move` proves that two bytes with equal keys induce the same
transition on every subset. Each key tests the byte against every distinct
mask using [the same Rust function](../../gate-codegen/src/closure.rs)
as the destination scan. This requires the list of tests to cover the
graph. It allows any representative with the same key.

[`walk`](Frontend/TableProof.lean) derives the retained execution for every path
from the initial subset and the local construction of each table cell.
The state key includes a start flag. Even a transition back to the same
set of nodes after reading one byte must clear that flag. The input to
`RouteProof.selection` is one table for the host. Canonical paths consist
of graphic ASCII bytes, so their indices fit the 128 columns.

[ClassesProof](Frontend/ClassesProof.lean) uses the first occurrence of each
signature among the 128 bytes. Its representative is never later than
the current column and represents itself. Only those fixed points need
an extracted target scan and a pruning result. Other columns copy an
earlier destination. The mask collection may discard duplicates and
change order as long as it preserves membership.

[RepresentativeProof](Frontend/RepresentativeProof.lean) derives the first byte position
for each of the 128 signatures from an ordered map history for
`entry(key).or_insert(byte)`. Every row uses the same representative array
and history. Positions can skip indices when signatures repeat.

[RowProof](Frontend/RowProof.lean) extracts the Rust loop filling the transition
array. From a successful run it recovers an ordered trace of the direct
calls and proves that every copied column agrees with its earlier
representative in the final array. The invariant of the callback may
change after an insertion. The caller relates those calls to the subset
map and the array to the stored state.

[InternProof](Frontend/InternProof.lean) models successful subset lookups and
insertions. New IDs are the vector length before appending. Every
previous lookup still resolves to the same node list at the end.
Destinations use a false start bit and therefore never resolve to row
zero, even if the initial subset reappears. This derives the initial
and transition equations used by `walk` from one construction history.

The Rust caller must still realize that history, including the standard
collection semantics, the map trace, callback state and row
reads. Other obligations include local edge constraints, node layout,
zeroed activity buffers, mark-buffer history and membership-preserving sorting.
No per-path run or expected winner is an input to the theorem.

### Pruning before subset interning

The builder labels each owned node as a main node, an accept node,
a pending exclusion or an exclusion marker. It does this once, avoiding
repeated searches through each rule's exclusion list during determinization.
[`summary_correct`](Frontend/ActivityProof.lean) shows that scanning the active set
from a zeroed buffer produces exactly the three activity flags per rank.
`retain_correct` connects the Rust filter predicate to the mathematical
cut, including unowned nodes and already excluded rules. These proofs
assume the buffer covers every rank.

[OwnerProof](Frontend/OwnerProof.lean) derives correspondence between terminal
labels and predicate rows from an allocation and write history.
Allocations may be interleaved with other writes. Each terminal write
must be in bounds and target a node without a prior terminal label.
The proof uses the order of the rank list to distinguish predicate IDs.

[MarkProof](Frontend/MarkProof.lean) constructs that history from the extracted
allocator and terminal label writes. A rule allocates all its vertices
before assigning the accept and marker labels. The endpoint IDs must be
fresh for this rule and strictly increasing in allocation order. Together
with successful Rust indexing, these facts exclude duplicate writes.
The outer builder supplies the call sequence and the standard sort
contract. [KeyProof](Frontend/KeyProof.lean) derives the rank order.

[`pruned_winner`](Frontend/PruningProof.lean) discharges `Frontier` for the
[Rust pruning decisions](../../gate-codegen/src/pruning.rs). The induction
starts after the initial closure. Before a permanent winner, each rule
either has the same nodes on both sides or is excluded on both sides.
No constraint is needed on lower-priority rules after that winner.
Shared nodes agree throughout. In particular an unanchored search that
restarts later cannot undo an earlier exclusion.

### Literal routes and exclusions

[TrieProof](Frontend/TrieProof.lean) characterizes a node by its incoming edges
in the unpruned graph. A start edge anchors the root. Each byte edge
extends the matched key by one byte, and an unconditional link preserves
it. Sharing outgoing branches does not change this result.

[BitProof](Frontend/BitProof.lean) checks the extracted bit operation on all 256
byte values. It returns zero above 127 and a singleton mask otherwise.
[LiteralProof](Frontend/LiteralProof.lean) derives the enabled transitions from
the incoming labelled arcs and the extracted terminal-edge function.

An exact location reaches its terminal only at EOF. A prefix ending in
a slash can enter its terminal immediately. Other prefixes require EOF
or a following slash. In contrast, an escaped exclusion stays matched
after any suffix, including a suffix starting inside a path segment.
The empty exclusion can use a direct start edge.

[LanguageProof](Frontend/LanguageProof.lean) combines the main predicate with
the exclusion markers. `Boundary.raw` derives eligibility using the
ownership labels on those endpoints. The caller supplies the incoming edges
of the literal paths and exclusions.

### Regex eligibility

[Language](../TDFA/Language.lean) proves that successful ordered search
is equivalent to an accepting walk from some input position. A shortest
walk cannot revisit an instruction without consuming a byte. The argument
uses the fact that no instruction tests a capture. It applies to existence
of a match only. Capture choice still requires the ordered search proof.

[Recognize](../TDFA/Recognize.lean) decomposes such a walk at its first
byte. Pending instructions, a prior acceptance bit and an implicit fresh
start suffice to decide the remaining input. [PatternProof](Frontend/PatternProof.lean)
then requires a relation between these finite states and unpruned subsets
of the host graph. Initialization, preservation on graphic bytes and
agreement at EOF imply agreement on every canonical path, including
empty suffixes.

[BasisProof](Frontend/BasisProof.lean) derives that relation from paired sets of
graph nodes and regex instructions. Explicit restart and accepted points
make each transition distribute over unions. It suffices to prove that
each pair advances to a union of pairs on each graphic byte, and that
the two sides of the pair agree at EOF. Every union then satisfies the
same law. The empty union represents a dead state. There is no requirement
for a one-to-one match of graph nodes and regex instructions. Producing
these pairs from the two Rust lowerings remains open.

[NetworkProof](Frontend/NetworkProof.lean) characterizes the pre-pruning result
of the Rust graph at EOF using closed sets of consumed prefixes.
[EdgeProof](Frontend/EdgeProof.lean) connects those sets to the
[Thompson wiring theorem](../TDFA/Wiring.lean). The graph obligations
are static. They check every expected edge and exclude foreign incoming
edges. Outgoing branches at the shared root are allowed. The proof
distinguishes start, ordinary closure and end-only edges, including
a search that begins at EOF.

[NumberedProof](Frontend/NumberedProof.lean) relates local instruction targets in
the numbered search program to the same wiring model. As an alternative
to a union basis, [AlgebraProof](Frontend/AlgebraProof.lean) relates the two
layouts by structural laws such as splitting a byte class, associating
concatenation and exchanging alternatives. The result concerns whether
a match exists. Capture order still comes from the ordered program.

With both [automaton.rs](../../gate-codegen/src/automaton.rs) and
[tagged/search.rs](../../gate-codegen/src/tagged/search.rs) unified on the
pure zero-dependency [`CoreExpr` and 7-instruction `Program`](../../gate-codegen/src/regex_ir.rs)
(extracted via Aeneas with zero external definitions),
[Contract/Pattern.lean](../Contract/Pattern.lean) gives the independent
bytecode compiler and concrete `Pattern.read` discharging `ReadPattern` in
[`Producer.FullLocal`](Compose/Producer.lean).
[PatternPairing](Frontend/PatternPairing.lean) universally proves capture
pairing (`compile_paired`) and start anchoring (`compile_anchored`),
[PatternRecognize](Frontend/PatternRecognize.lean) proves universal
recognition equivalence (`compile_recognizes`, plugging directly into
`HostProof.MainCall.direct`),
[LoweringProof](Frontend/LoweringProof.lean) connects the Aeneas-extracted
`regex_ir::compile_program` and `is_always_start_anchored` directly to
`Contract.Pattern`, and [ProgramTracker](Tagged/ProgramTracker.lean) builds a
direct 1-to-1 `WalkProgram.Tracker` (`owner := id`, `aux := []`) including the
`range.start <= hi` guard before `interval::restrict`.

[MaskProof](Frontend/MaskProof.lean) proves the extracted Rust class loop sets
exactly the ASCII bits accepted by its membership callback. Interpreting
the Unicode or byte ranges supplied by regex-syntax is the caller's
obligation.

[RepeatProof](Frontend/RepeatProof.lean) follows the extracted
[repetition builder](../../gate-codegen/src/thompson.rs). For every
valid pair of bounds, a successful call appends the exact Thompson edge
sequence for the counted relation. The builder contract describes fresh
node allocation, epsilon insertion and compilation of the child. The
theorem allows the child to match empty input and does not assume the
budget is large enough to finish. It concerns recognition, leaving
greedy and lazy capture choices to the ordered search.

[AllocationProof](Frontend/AllocationProof.lean) verifies the extracted Rust
node allocator and adjacency insertion. The allocator appends both an
empty row and the supplied owner. Insertion preserves existing arcs and
adds exactly the requested arc as a set, allowing duplicate writes.
Given these rows and a [batch](../TDFA/Batch.lean) of predicates, the
proof derives the graph layout for every member of the batch.

[EmissionProof](Frontend/EmissionProof.lean) composes those operations. Starting
with the single loop on node zero, the call trace may interleave trie
insertions and regular expressions. Its constructors follow atomic
edges, alternatives, concatenation and the extracted repetition loop.
For every predicate in the resulting graph, the local numbering and
rewrite witnesses suffice for agreement with the search program.
The outer Rust HIR dispatch still has to produce such a trace.

[PrefixProof](Frontend/PrefixProof.lean) treats an exclusion as a start assertion
followed by a literal word. Splitting the word across atoms or adding
epsilon padding preserves byte-prefix matching, including an empty
prefix. The caller supplies the structural link from the escaped HIR
to those atoms. The direct incoming-edge proof remains available.

[IndexProof](Frontend/IndexProof.lean) shows that extending the graph with new
literal or regex rules preserves incoming arcs at existing trie nodes.
[HostProof](Frontend/HostProof.lean) composes the per-rule results across an
arbitrary list of rules covering a host. It derives the final language
layout from the construction calls, even when literal locations and
exclusions are interleaved with regex patterns. The trace must identify
the path reached by each trie lookup and the HIR fragments for each
pattern and exclusion.

[Frontend.assemble](Frontend/RouteProof.lean) combines both projections of the
rule builder. [RoleProof](Frontend/RoleProof.lean) derives the pruning conditions
from owner agreement, terminal loops and the permitted incoming edges
of an anchored exclusion. [TerminalProof](Frontend/TerminalProof.lean) obtains
the loops from endpoint allocation and label writes. The constructor
still takes the owner and exclusion edge constraints, the two call
traces, the predicate array and the subset builder observations. It does not extract the outer Rust driver.

[SequenceProof](Frontend/SequenceProof.lean) connects two further Rust loops to
the same trace. A literal and a concatenation both allocate a private
exit after each item. Alternatives share their entry and exit. Every
successful sequence, including the empty one, and every successful
nonempty alternation produces the indicated trace provided the child
callbacks do so on the elements of that slice.

### Native byte patterns

Both native emitters use [the same Rust writer](../../gate-codegen/src/selectors/ranges.rs).
[`ranges_correct`](Shared/RangeProof.lean) determines the exact text appended for
every input, including the empty list, provided each key has a representable
successor. For nonempty inputs, `roundtrip` reads the decimal literals,
inclusive intervals and alternatives back into the original ordered list,
including duplicates. Both arrow spacings leave the continuation intact.
[Arm.expand](Tagged/ArmsProof.lean) supplies the parser with the text length
plus one, counting the separators. The native matcher consumes these
decoded labels. Group formation, the
fallback arm and the surrounding match syntax are separate obligations.

### Control states

The plain DFA minimizer, prefix partition, projection of tagged rows to
plain rows and tagged control quotient use the same
[Rust check](../../gate-codegen/src/simulation.rs).
It compares the initial state, the EOF action on every row and every
transition under a supplied map. Projection observes only route winners,
whereas the tagged quotient compares the whole EOF action and each edge's
program ID. [`check_sound`](Shared/SimulationProof.lean) recovers the row and
edge invariants from a successful return of that loop. `all_paths` proves
that both machines produce the same sequence of edge labels and the same
EOF output on every finite sequence of valid columns, including the empty
sequence. `canonical` proves that every byte of a successfully normalized
path fits the plain and tagged windows and round-trips through the column
offset. The row accessors and shared program pool are the interface to the
caller.

### Winners after minimization

[`DfaProof.minimized`](Frontend/DfaProof.lean) links the subset table to the
minimized DFA. The local `Layout` ties each source row to its interned
state ID, outgoing destinations and extracted EOF scan. From this layout
and a successful production map check, every canonical path through the
minimized graph returns the specified winner. A failed lookup and a
successful lookup with no matching route remain distinct.

`projected` transfers that result back through the tagged graph's
winner-only projection. It proves the offset from graphic columns 0–93
to plain columns 33–126. `request` combines the minimized winner with
the implicit capture semantics and the IAP token program emitted for the
same input. The winner-only comparison cannot establish capture offsets.

### Materialized captures and IAP

[`TaggedProof.Build.select`](Tagged/TaggedProof.lean) combines the two map
checks with the [tracker theorem](../TDFA/Materialize.lean). A single
`Build` describes the host before any request is supplied. It connects
the projection's rows to the materialized graph by ID, destination and
EOF winner. The proof derives the winner needed by the trackers, then
decodes the actual bank output to recover the route and capture spans.

`TaggedProof.request` combines that result with the IAP token program
for the same accepted input. It does not consume a per-machine certificate
or a per-request answer. It still requires the builder to establish the
local subset layout, graph invariants, per-pattern tracker equations,
empty operands where appropriate and the parser's capture discipline.

[`LiveTrackProof`](Tagged/LiveTrackProof.lean) uses the same reverse traversal
as plain hosts. The checked projection maps a tagged row to its plain
DFA state. A winning pattern occurs in that state's live list, and each
predecessor on the path also contains the pattern. A tracker therefore
needs to supply search and layout equations only at live entries.
The proof does not assume a tracker at each point along a request.

[LiveOrderProof](Tagged/LiveOrderProof.lean) shows that every destination list
is a subsequence of its duplicate-free source. The extracted Rust cursor
therefore terminates in bounds at the unique source index of each ID.
This holds for any order of distinct propagation jobs. The projection
lifts the cursor result to each graphic byte of a materialized row.

[Layout](../TDFA/Layout.lean) derives register offsets from the cell
counts of the preceding live patterns. Their widths and program sizes
may differ. At EOF the saved bit suffices because no consuming transition
can append a pending thread. The remaining layout obligations concern
the actual keys, concatenation of the individual results in live-list
order and interning of keys and transfers.

[`Pairing.paired`](../TDFA/Pairing.lean) reduces the capture requirement to
local facts about the numbered program. Each requested group starts
absent. A left endpoint starts a new interval and a right endpoint
completes an active one. A new iteration can overwrite a previous pair.
At acceptance a group must be complete or absent, with absence forbidden
for group zero. Induction over the backtracking search proves both bounds
and ordering, even for unanchored attempts and empty matches. The builder
still needs to establish the allowed phases at each instruction.

[`Stack.execute_correct`](../TDFA/Stack.lean) connects the explicit
priority stack to the recursive ordered search. Each previously unseen
instruction can increase stack depth by at most one after binary lowering.
Twice the number of unvisited instructions plus the stack length decreases
on every step. A closed region with no accepting or consuming exit justifies
omitting an anchored start away from position zero.

[WalkProof.correct](Tagged/WalkProof.lean) checks the extracted production
[worklist loop](../../gate-codegen/src/tagged/walk.rs) against a
[top-first stack](Tagged/WalkModel.lean) for any successful traversal. Each PC
is processed once. A consuming successor keeps its first tag vector.
An accept replaces the fallback and cuts the remaining stack without
discarding earlier successors. The transfer concatenates pending vectors
in order and appends the saved vector last. [WalkVec](Shared/WalkVec.lean)
proves the reverse push order for arbitrary slices, including empty ones.
[Vec::pop](Walk/FunsExternal.lean) is modeled by reading and removing
the last element. Copy must clone identically. The callbacks must account
for visited PCs, successor membership and decreasing work budget.

[WalkClosure.exact_output](Tagged/WalkClosure.lean) links that traversal to
`Stack.execute`. [WalkSets](Tagged/WalkSets.lean) derives both callback invariants
from separate set insertions. [WalkMap](Tagged/WalkMap.lean) proves that decoding
Rust `moves::Source` commutes with the traversal. [WalkFan](Tagged/WalkFan.lean)
expands a wide union as left-associated forks whose private PCs are
visited before the first real alternative. [WalkLink](Tagged/WalkLink.lean)
simulates the worklist on the numbered binary program. Private nodes
cannot be destinations of real instructions or appear in the initial
stack. Their removal therefore cannot suppress another alternative.

[SeedProof.Input.correct](Tagged/SeedProof.lean) checks the extracted
[stack initializer](../../gate-codegen/src/tagged/moves/seed.rs).
It derives the pending rows and fallback from the old bank, using
`SlotsProof.old_correct` at their actual indices. An eligible fresh start
goes below the pending threads and starts with all endpoints unset.
An existing fallback suppresses the start.

[GroupSlots](Tagged/GroupSlots.lean) models the first-use group list, proves that
each retained reference reads its original group, derives the two endpoint indices
from the paired insertions in the slot map, and (`GroupSlots.from_parse`) connects
directly to the Aeneas-extracted [`interpolate::parse`](../../gate-codegen/src/interpolate.rs)
verified in [TemplateProof](Shared/TemplateProof.lean) against
[Contract.Template](../Contract/Template.lean). Metadata normalization and
correspondence of the actual map insertions remain at the boundary.

[WalkProgram](Tagged/WalkProgram.lean) uses one instruction graph and one
slot index for every byte and EOF of a lane. It proves the local actions
for anchors, requested and ignored captures, forks and byte transitions.
[WalkBytes](Tagged/WalkBytes.lean) allows a sparse or dense lookup to stand for a
binary tree of disjoint byte ranges. The private test nodes may disappear
from the worklist because at most one leaf consumes, with identical tags.

Live lanes carry successful Rust calls at EOF and at each representative
byte, with the actual successor IDs, saved bit and transfer connected to
the builder's output. The resulting control and flattened moves are
proved from those calls. The builder still owes the numbered graph and its embedding
of real IDs, slot metadata, representable input layout, callback effects
(including the NFA adapter) and wiring of outputs to rows and edges.

[`IntervalProof`](Tagged/IntervalProof.lean) extracts the [interval operations](../../gate-codegen/src/tagged/interval.rs).
Given the first candidate transition ending at or after the current byte,
the shortened window is nonempty and agrees on that transition or gap.
For a sorted disjoint sparse list, the prefix rejected by the partition
and the suffix after the candidate cannot affect the narrowed window.
[DenseProof](Tagged/DenseProof.lean) proves that the extracted dense scan
returns the longest initial run of equal successors when its comparisons
succeed. A returned error comes from an in-bounds comparison and leaves
the window unchanged. A run cannot cross a byte-test boundary at which
the successor changes. The final scan also stops before any change of
the plain DFA successor.
[`ReuseProof`](Tagged/ReuseProof.lean) combines these facts with the
[stack inspection theorem](../TDFA/Inspect.lean). It suffices to cover
the byte tests actually visited by the representative, including tests
whose consuming successor was already seen. A test wholly outside the
window cannot change its answer. For a candidate test the extracted
restriction must cover the final window. The resulting agreement extends
to the entire frontier, including the winning capture history. The
standard library partition contract, agreement of the dense comparison
with the NFA lookup, and coverage of every visited instruction by these
tests remain separate obligations.

This covers the materialized graph before register optimizations.
[SelectorText.built](Compose/SelectorText.lean) composes it with reductions,
backend layout and emission under the corresponding construction traces.

### Changes of register layout

When removing dead cells or sharing equal cells, the old and new programs
can have different labels. [`Related`](Tagged/ProjectionProof.lean) requires
each retained old cell to equal its image in the new bank. Several cells
can have the same image. `projection_correct` proves that the extracted
check preserves this relation across one parallel assignment. Starting
from related banks, `finish_correct` transports it through any finite
sequence of checked transfers and all successfully renamed EOF reads.
The caller must establish the initial relation and supply the layouts
and transfers of the actual path.

### Parallel assignments

[`old_correct`](Tagged/SlotsProof.lean) proves the actual Rust loop that builds
the sources for a pending thread or saved match. For any representable
layout, entry `j` reads register `base + thread * width + j`. This is
the same [`old`](../TDFA/Bank.lean) used by the symbolic compiler.

Both the native and packed-table backends call [the same loop](../../gate-codegen/src/tagged/moves.rs)
to omit unchanged registers and emit the other assignments in destination
order. [`lower_correct`](Tagged/MovesProof.lean) proves that the extracted loop
terminates for every Rust operand slice. It emits distinct, in-range
destinations. Reading every right-hand side from the old bank gives the
specified result for every register, including swaps, clearing a cell
and recording the current position.

`every_path` applies this result to all machines with at most 256
destinations per transfer and old-register indices below 256. All starting
states, register contents, input positions and finite paths are quantified.
The model retains the input graph's transitions and EOF actions. The generic loop
theorem also applies to the [Rust operand writer](../../gate-codegen/src/tagged/moves/render.rs).
[`rendered_transfer`](Tagged/RenderProof.lean) relates both tuple fragments
to the same ordered writes and their effect on the old bank. `finish`
proves the exact EOF expression for every even-length operand list,
including absent endpoints, the missing route and the full path length.
The proof trusts string appends and unsigned decimal formatting. The
[branch printer](Emit/FrameProof.lean) and [finite execution](Emit/FiniteProof.lean)
cover the enclosing syntax, transfers and register bounds. The concrete
implementation of `Spans::new` remains outside this proof.

### Composing register optimizations

[`ReductionProof.Reduces.preserves`](Tagged/ReductionProof.lean) lifts the Rust
checks to whole machines. Each projection uses successful edge checks
and the renamed EOF operands, starting with related zero banks. For a
control quotient, both layouts must refer to the same program pool and
expose register counts, winners and ordered finish operands to the Rust
check. The proof interprets the common program trace to show equality
of every endpoint. Skipping an optional pass also preserves the result.

`ReductionProof.request` combines those steps with the materialized
graph, the extracted sparse move generator and the IAP module. It covers
any finite sequence of the checked passes. The postcondition concerns
the execution of the assignments passed to the writer. The builder must
still establish the local layouts and connect those assignments to the
source emitted by both backends.

### Early returns

[`IdentityProof`](Tagged/IdentityProof.lean) checks the extracted predicate used
for terminal rows and zero program IDs. A transfer that the predicate
accepts leaves the register bank unchanged. If all 94 graphic transitions
are such self-loops, returning immediately is valid for any graphic
suffix. EOF operands must still use the full path length. An incoming
transfer must still run before returning, even on the last byte.

### Native and table handoffs

[`HandoffProof.selection`](Tagged/HandoffProof.lean) allows several dispatch
locations to represent the same optimized state. A location can be an
inlined native block, a loop, a dispatch arm or a decoded table address.
Its outgoing command either passed the Rust identity check or came from
the extracted sparse assignment loop. The transfer executes before the
destination, including on an edge into a terminal block. `emitted` ties
the ordered writes to the tuple fragments printed by the Rust callback.

The proof quantifies over arbitrary partitions with local `Layout`
evidence. [PackedRows](Tagged/PackedRows.lean) derives the table handoffs from
checked rows. The partition itself must still relate each location to
the reduced graph. No assumption about the complete run is needed.

[`PackedProof`](Tagged/PackedProof.lean) models the suffix loop over a byte array.
A little-endian cell recovers the address and operation when both fit.
The proof permits shared terminal addresses and uses the full path length
when the loop stops early. Local obligations cover the class lookup,
the stored edge and program, EOF rows and closure of the table region.

[`NativeProof.selection`](Tagged/NativeProof.lean) joins the two backends. For
both the plain and tagged alphabets, [GroupProof](Tagged/GroupProof.lean)
models collecting bytes by destination or by destination and command ID.
One group becomes the fallback. The choice of fallback and the order of
the remaining groups do not affect the result. Distinct keys give
disjoint byte sets, so filling slots in order agrees with taking the first
matching emitted range. [ArmsProof](Tagged/ArmsProof.lean) uses the extracted
Rust range loop to recover those bytes. The path proof covers entry into a packed suffix at
any byte, including immediately before EOF.

[`CellsProof`](Tagged/CellsProof.lean) extracts the [bit-field operations](../../gate-codegen/src/tagged/emit/table/cells.rs)
used by the Rust table builder. For any shift below 64 and fields fitting
their allocated bits, packing succeeds and readback returns both original
values. [`CellArrayProof.index`](Tagged/CellArrayProof.lean) proves agreement with
the decoded cell at any index of the concatenated low bytes, regardless
of the surrounding words. The byte conversion and slice copies use their
standard list semantics. [`WidthProof.read`](Tagged/WidthProof.lean) derives
the shift and capacity bounds from the target count, maximum operation ID
and the eight-byte limit. It models leading zeros, ceiling division and
rounding to a power of two mathematically. The standard library calls and
the construction of the word list remain outside extraction.

[PackedWriter](Emit/PackedWriter.lean) and [Readback](Tagged/Readback.lean) connect
the emitted dispatch and cell reads to those instructions. The remaining
obligations include the target layout and bounds on address arithmetic.

## Plain selectors and the request boundary

[`PlainProof.partitioned`](Frontend/PlainProof.lean) explains when a host can
omit capture tracking. Seed every capture-using EOF winner and propagate
membership backwards over graphic edges. If the root set is empty,
every winner on a canonical path has an empty projection. This permits
dead capture rules. The two extracted simulation checks relate the raw,
minimized and prefix-partitioned states in their respective directions.

[`LiveProof.propagate`](Frontend/LiveProof.lean) proves the extracted
[reverse traversal](../../gate-codegen/src/tagged/live.rs) appends the
current ID exactly once at each reachable state and leaves every other
list unchanged. The budget may reject the build. The theorem applies to
successful calls for any budget implementation. [`LiveSetProof`](Frontend/LiveSetProof.lean)
lifts this to an arbitrary sequence of distinct IDs from empty lists and
derives `NoTags` when the root list is empty. The other fast path
establishes it from empty capture requests on all rules, without running
the traversal. [ReverseProof](Frontend/ReverseProof.lean) and the schedule proof
derive edge and seed coverage from one scan and an ordered sequence of
jobs. The host compiler must supply those enumerations.

[`PlainEmitProof`](Plain/PlainEmitProof.lean) models native blocks, direct
returns and table rows. A tagged table destination can terminate before
EOF. The extra one stored with each route ID keeps route zero distinct
from a miss. The proof requires local output and edge correspondence for
each represented location. [`PlainLayoutProof`](Plain/PlainLayoutProof.lean)
derives that correspondence from stored cells, correct grouping of native
keys and terminal self-loops. It bounds addresses and tagged destinations
under the 4,194,304-cell and 4,096-route limits.

[PlainArrayProof](Plain/PlainArrayProof.lean) derives the cell reads used by
this layout proof from the two flattened arrays. A byte's class comes
from its column of destinations across all table rows. The representative
has the same destination on every such row. Each row is followed by
its EOF word. Both the byte lookup and EOF lookup are in bounds, including
the last row. [ColumnsProof](Plain/ColumnsProof.lean) derives coverage and the
128-column bound by scanning the alphabet in order. Existing class IDs stay
stable when new keys arrive.

[ArrayProof](Shared/ArrayProof.lean) recovers the elements written by the
[Rust array writer](../../gate-codegen/src/selectors.rs) from a declared
length, leaving the suffix untouched. Both emitters use this writer for
class IDs. [TableText](Emit/TableText.lean) extracts the plain table function
writer, including the selection of 16-bit or 32-bit cells. Its reader
recognizes the loop, both uses of the high bit, the EOF column and both
arrays. Given the 256 class entries and the cell count, `roundtrip`
restores the four table fields of the executable program and consumes
exactly the generated function. The driver below supplies the class map and flattened cells.

[TableOnly](Emit/TableOnly.lean) supplies a concrete body reader for plain
selectors entered directly through the table. `selection` consumes
the entire wrapped function body. For every canonical path it returns
the specified winner and spans, assuming the writer calls, driver
entry suffix, graph construction and array layout in `Wrote` and `Rows`.
The dispatcher is empty. Native branch obligations apply only to actual
rows requiring native code. The unified reader below also handles mixed plain selectors. See [Reading tagged selectors](#reading-tagged-selectors) for captures.

[StateProof](Plain/StateProof.lean), [TargetProof](Plain/TargetProof.lean) and
[RowCells](Plain/RowCells.lean) extract the [plain row loops](../../gate-codegen/src/state.rs).
Successful terminal checks imply a self-loop on every byte in the
alphabet. Each distinct selected row receives both an ordinary offset
for native handoff and a table address that may encode the final answer.
With initially absent addresses and an empty output vector, successful
writes imply that every representative edge stays in the selected rows.
The result is exactly the flattened sequence, including EOF words.

[CellLayout](Emit/CellLayout.lean) composes those results with `TableOnly`.
The hypotheses now describe the calls, input rows, ID order, capacities
and the dictionary adapter. The proof derives cell contents, closure, terminal
recognition and decoded behavior. `Entry` links the Rust state slice
to the partition. `Visit.entry` shows that a direct table entry requires
no native blocks, even when some rows are absent from the table.

[ColumnProof](Plain/ColumnProof.lean) extracts the destination signature for
each input byte. [ClassScan](Plain/ClassScan.lean) interprets Rust's
`entry(key).or_insert(next)` as a functional dictionary. It proves
the actual loop builds the first representatives in byte order and
writes the final column indices, including the unused zero entries
above byte 127. `CellLayout` uses these results directly.

[Driver](Emit/Driver.lean) extracts the actual table driver together with
the [selector writer](../../gate-codegen/src/selectors.rs). A successful
call either finds no table rows, prepares offsets for native branches
or emits the entry call `table(path, 0)` after the table function.
[SelectIds](Plain/SelectIds.lean) proves that selection visits each enabled
row exactly once in ascending order. The [Option clone adapter](Router/FunsExternal.lean)
supplies standard library semantics for the initially empty addresses.
The driver proof checks the array length before the mutable slice is
written back, and the Rust limit before allocating the cell vector.

[Direct](Emit/Direct.lean) discharges the writer, driver and layout obligations
for the direct case. Given a plain graph construction and a successful
Rust `state::table` call returning no native offsets, `built` recovers
a selector by reading the wrapped Rust output. `selection` proves its
result on every canonical path. Neither the table flags nor the set of
routes is fixed. The graph construction and standard library adapters
remain separate obligations.

## Native dispatch and inlining

[PieceProof](Emit/PieceProof.lean) extracts the [native fragment writer](../../gate-codegen/src/selectors/native.rs).
It proves exact output for the fixed constructs, decimal state and route
identifiers, and the nonempty byte groups written as inclusive ranges.
The Rust writer streams answers into the existing buffer. These are
build-time changes only.

[LexProof](Emit/LexProof.lean) parses statement heads and byte patterns.
[TreeProof](Emit/TreeProof.lean) reads nested matches and [LoopProof](Emit/LoopProof.lean)
reads the outer dispatcher. The induction threads the output string
through the extracted fragment calls. Each subtree consumes precisely
its own text, preserving an arbitrary following suffix. The parser's
recursion budget comes from the character count of the generated text.

[SourceProof](Emit/SourceProof.lean) gives native plain selectors a syntax
with anonymous nested branches, explicit jumps, early returns and table
handoffs. A jump must resolve to a branch, including on empty input.
`simulate` proves agreement with the logical program for every byte
sequence given the block and label correspondence. `DecisionProof`
accepts this syntax without inventing labels for inlined states.
[PlainText](Emit/PlainText.lean) recovers this syntax and
[OuterProof](Emit/OuterProof.lean) derives the correspondence from renderer calls.

[PlainText](Emit/PlainText.lean) provides the same reader for plain table,
native and mixed output. [BindProof](Emit/BindProof.lean) tracks each jump
introduced by an inlined child and each pop from the outer worklist.
A completed trace provides every required label, including label zero,
and binds each emitted arm to its logical block. `built` derives source
recovery and the label correspondence from that trace. The trace relates
actual writer calls. The unextracted outer loop still has to produce it.

[PrepareProof](Emit/PrepareProof.lean) uses the other successful return of
`state::table`, which provides offsets for native dispatch. It derives
the row layout for both an empty table partition and a mixed one.
Every selected target read from the offset vector gives the address of
the corresponding table row. For empty partitions the proof supplies
unobservable table fields to the logical program. No table text is emitted.
`built` needs the native grouping and worklist trace, alongside the graph
and the successful table preparation.

[TransferProof](Emit/TransferProof.lean) extracts the plain native transition
function. Given the prepared rows and a successful call, it proves
that a finished transfer writes either a table handoff or an early
return, a scheduled transfer writes a jump to the pending target and
an inline continuation still has the original buffer. This holds for
every sharing decision and nesting depth.

[BucketProof](Emit/BucketProof.lean) proves that the extracted grouping loop
returns exactly the bytes for each destination in ascending order.
The [dictionary types](Router/TypesExternal.lean) and [entry adapter](Router/FunsExternal.lean)
model lookup and mutable entry updates using the key comparator.
The proof relies on this standard library contract. It does not verify
the implementation of Rust's B-tree or its iterator.

[CollectProof](Emit/CollectProof.lean) turns dictionary iteration into the
grouping invariant. It allows any choice of default and any order of
the remaining distinct keys. [OuterProof](Emit/OuterProof.lean) composes the
plain emitter proofs. Given the graph and a `Render` trace, `selection`
holds for every canonical input using a single reader for native, mixed
and direct table code. In particular, nested calls are justified by
the extracted transition and the source parser sees no original state
IDs for inlined branches. Deriving the trace from the complete Rust
driver, including standard collection iteration, is still required.

[DispatchProof](Tagged/DispatchProof.lean) describes the worklist of outer
dispatcher arms. Each new arm schedules all jumps from its body, including
those nested inside inlined blocks. The proof allows repeated insertion
and arbitrary pop order. Once the queue is empty, every reachable jump
has a destination. Missing dispatcher arms explicitly fail execution.

[PlacementProof](Plain/PlacementProof.lean) applies the result to both emitters.
A block can consume a byte and inline, jump back into the dispatcher,
repeat locally, or delegate a suffix to a table. The 12-level inline
budget resets on a dispatcher jump. A local loop preserves its depth and
applies the register transfer on every iteration. The proof still needs
a link from Rust's actual worklist to the history and from rendered blocks
to these instructions.

[`DecisionProof.compiler`](Emit/DecisionProof.lean) brings plain and tagged
hosts under one execution contract. The decoder reads a selector,
raw metadata tables and predicates from a program. It has no access to the
configuration. A missing observation propagates as failure. In particular,
a predicate failure cannot satisfy the theorem by returning denial.
The theorem derives the selector and whole request clauses of
[`Correct`](../Contract/Compiler.lean) from the local builder obligations,
table correspondence and the Rust policy backend contract.
[Metadata.decode_render](../Contract/Metadata.lean) derives all route and
policy bindings from the table contents, checking lengths and indices. Proving the
remaining `lowering` premise for the production generator is still required.

## Reading tagged selectors

[OperandProof](Emit/OperandProof.lean) reads source operands and complete
capture results. It proves recovery from the extracted finish writer
for paired endpoints and empty misses. The boundary operand is `i`
on a transfer and `path.len()+1` in an answer.
[AssignProof](Emit/AssignProof.lean) parses both sides of a destructuring
assignment. It uses the left-hand side to determine the arity of the
right-hand side. For every successful call of the extracted lowering
routine, executing the recovered assignments on the original register
bank gives the specified transfer. The surrounding tuple delimiters
and the choice to omit an empty assignment are modeled in `statement`.

[ByteText](Emit/ByteText.lean) reads the escaped byte literal and checks the
repeated chunk size and address mask. All 256 byte values are covered
by kernel reduction. The encoder models Rust's `ascii::escape_default`.
[DispatchText](Emit/DispatchText.lean) reads operation IDs and numbered exits.
[PackedText](Emit/PackedText.lean) composes these with the class map reader.
For 128 classes and well-formed exit values, it recovers the entire
table function and leaves an arbitrary suffix untouched. The extracted
writer is covered below.

[BranchProof](Emit/BranchProof.lean) interprets tagged native branches.
An unlabelled continue repeats the local loop. A dispatch continue
jumps through the label map. Assignments read the old bank in parallel,
each transition consumes one byte, and a table handoff resumes at the
remaining suffix. Given label and entry correspondence, `simulate`
proves agreement with the mixed machine for arbitrary paths and banks.
The bank here is a function. The theorem alone does not establish safe
indexing of the finite Rust array.

[TagHead](Emit/TagHead.lean), [TagTree](Emit/TagTree.lean) and
[TagText](Emit/TagText.lean) recover complete tagged bodies, including
nested tests, jumps, table entry and local loops. The parser checks
that the table function and entry agree on bank size. Its round trip
assumes the printed grammar, valid answer pairs and byte patterns.
The call trace described below supplies these grammar derivations.

[SelectorText](Compose/SelectorText.lean) fixes the body reader across all
hosts. It distinguishes the plain adapter from a tagged declaration by
its first character. `selection` proves that a body with an `Emitted`
derivation computes the reference selection on every canonical path.
`compiler` composes it with the module and policy theorems. The remaining
frontend obligation includes producing the traces for every accepted
build, including the targets of tagged jumps. [PlanText](Shared/PlanText.lean) handles
the serialized plans. Site metadata and Rust backend interpretation
remain explicit interfaces.

[RegisterProof](Emit/RegisterProof.lean) discharges register bounds on
every executed native branch and packed suffix. It derives sorted,
distinct destinations, in-range writes and safe reads from extracted
move lowering, graph well-formedness and a bank large enough for
each row. The proof checks even writes whose values are never used.

[FiniteProof](Emit/FiniteProof.lean) runs the tagged selector with exactly
the parsed number of cells. Each read and write can fail. The proof
relates simultaneous updates and final answers to the functional bank.
The combined compiler theorem now uses this finite execution, with
graph validity and the successful maximum of row counts as explicit
premises. Offsets are mathematical naturals.

[GraphProof](Emit/GraphProof.lean) connects the post-reduction Rust
`graph::check` to `TDFA.wellFormed`. Induction covers the rows,
all 94 outgoing edges per row, and every operand. It also recovers
valid destination indices and the expected capture arity. [GraphInput](Emit/GraphInput.lean) supplies the two callbacks on
dereferenced program slices and the same plan table used by liveness.
The frontend supplies the check trace and the maximum row width.

[FrameProof](Emit/FrameProof.lean) proves the literal syntax emitted by
the extracted tagged native writer. The return and byte-test cases
compose the existing pair printer with the branch template. The
trace below describes the surrounding traversal.

[TagCalls](Emit/TagCalls.lean) reconstructs each recursive branch from
the extracted writer, range compiler and tuple lowering. Induction
relates the printed branch to its mixed-machine location, including
the local self-edge. [TagDriver](Emit/TagDriver.lean) resolves jumps
against the emitted label list and reconstructs the complete entry
and its parsed bank size. The combined theorem takes these calls
instead of assuming an externally supplied syntax tree and label proof.
The trace still has to account for target choice, label availability
and the order of calls. The packed prefix is modeled separately.

[PackedWriter](Emit/PackedWriter.lean) now supplies the table prefix
from the extracted cell, class-array, exit and dispatch writers.
The parsed operations and results are determined by the calls in
emission order. Byte escaping, the low-bit mask calculation and
the outer calls connecting these inputs to the packed graph remain
explicit boundaries.

[PlanProof](Shared/PlanProof.lean) extracts the complete capture-plan writer,
including the case where every plan is absent. When at least one plan
exists, each missing entry consumes one route index. Text pieces use
the same proved string literal routine as IAP. [The string adapter](Generator/FunsExternal.lean)
models a borrow of owned UTF-8 bytes, bounded by the target word size.
This covers serialization of the given plan. Parsing a replacement into
a plan and assigning capture slots still require a frontend proof.

[PlanText](Shared/PlanText.lean) parses the entire array of optional templates,
including quoted Unicode and escaped delimiters. Its round trip fixes
the plan grammar used by the module backend. The frontend supplies
the emitted calls. No external predicate chooses which templates count
as syntactically closed.

The body readers consume exactly one host function body. `BodyText.framed`
proves that the same selector is recovered for every following suffix,
including subsequent functions and the static selector array. The readers
use the syntax of the generated loops and tables to find the boundary.

The whole-module parser `ModuleText.read` takes bytes and a function-body
reader. It checks sequential host numbers, matching table references,
the number of slots, the complete plan syntax and the end of input.
`ModuleText.roundtrip` recovers the indexed selectors without receiving
any host count, byte ranges or declaration as input. This theorem checks
plan framing. It does not assert that a replacement uses the right groups.

[FilesProof](Compose/FilesProof.lean) instantiates the decision interpreter with
the UTF-8 readers for both generated modules. Only the site data reader
remains a parameter. `domain` proves that retaining the source files
preserves exactly the successful Rust builds. `source` proves the three
observations of `CodegenCorrect` for those files under `Lowering`, which
still requires pattern definitions, metadata agreement and producer
traces for all successful builds. No request result appears in that premise.
`compiler` additionally needs `Implements` to transfer defined source
observations to a running binary. Neither rustc nor the runtime is verified.

[StreamProof](Compose/StreamProof.lean) extracts the production host loop in
`selectors::stream`. Induction over the remaining slice proves the order,
host numbers and two-buffer call sequence for every successful run,
including the empty input. [StreamLink](Compose/StreamLink.lean) feeds that sequence
to the source theorem. The caller now supplies one stream invocation,
a local compilation contract for each host and the final write. The
optional range observer may carry state but cannot replace either buffer.

[Readback](Tagged/Readback.lean) extracts the per-row Rust checker. The
[packed layout](Tagged/PackedRows.lean) derives the byte and EOF clauses of
`Packing` from the checked rows, including transitions to terminal
locations. The remaining inputs describe the class slice, graph edge
callback, emitted operations, finish numbering and a zero-extended
little-endian chunk with representable fields. `CellsProof.unpack`
connects the Rust bit operations to the source decoder.

[Runtime.accepted](IAP/Runtime.lean) runs the parsed policy tokens
against the extracted `Snapshot` methods. Every successful modeled build
yields representable arguments for every test, including skipped operands.
Results of the Rust calls determine which tests execute next. The theorem
proves the decision and ordered read trace for every pair of Rust indices
and every snapshot. `Runtime.claims` relates that execution to the named
policy for any snapshot satisfying the claim extraction contract. The
control-token interpreter models Rust short-circuiting. It does not
extract the compiled machine code or verify session construction.

The cursor, EOF boundary and register contents in `FiniteProof` now
have a finite unsigned range. Each consumed byte advances the cursor
with overflow checking. An early return and a packed handoff both keep
the original end offset. The source interpreter uses the smallest upper
bound that represents the full length plus one, keeping the specification
total on arbitrary finite paths. `FiniteProof.usize` proves identical
raw outputs with the target `usize` bound for paths up to half its maximum
value, the size limit for a Rust byte slice. Table address arithmetic is
separate from this offset result.

[ReaderDecision](Compose/ReaderDecision.lean) uses those calls on the selected
route. `ReaderIds.native` obtains machine-sized policy and client IDs from
the original declarations even in the presence of forward-auth gaps.
`ReaderDecision.request` proves agreement for any Rust input representing
the request context. [SessionInput](Compose/SessionInput.lean) constructs one
such representation from every context whose subject and slot vectors
fit the modeled slice sizes. Guards, external decisions and the contents
of an authenticated session are inputs. Session validation and the HTTP
effects of an allowed action are outside this theorem.

[Producer](Compose/Producer.lean) runs the extracted stream, table borrowing
and module finish as the selector producer inside the accepted build.
`Producer.trace` obtains the ordered calls, complete file and validity
of every pattern from successful execution and `Local`. This premise
still requires the typed site adapter and the host compiler contract
for every successful callback. `Producer.requests` uses the extracted
session readers. `Producer.universal` separately exposes Nix projection
and backend assumptions when stating the goal for compiled programs.

## Route ordering

[KeyProof](Frontend/KeyProof.lean) follows the extracted Rust `priority::key` loop
over the original bytes. Every successful prefix key has exactly the
length of the percent-encoded literal. The final key field is the original
declaration index, so even an unstable sort preserves declaration order
within each tie. Given the standard sort contract (ordered permutation),
`KeyProof.order` identifies the resulting indices with the stable reference
order in [RankProof](Frontend/RankProof.lean). `RouteProof.Frontend` uses this
derivation for predicate rows. The surrounding iterator and standard
library sort implementation are outside extraction.

## Recognition evidence shared by both backends

Both `PlainEmitProof.Build` and `TaggedProof.Build` now consume
[RouteProof.Construction](Frontend/RouteProof.lean). It reconstructs the language
and owner layout from graph construction and label writes, and interprets
the standard library binary search as membership in the sorted EOF queue.
[TerminalProof](Frontend/TerminalProof.lean) proves that every accept and marker
label has a full byte self-loop. The proof follows the graph extensions
for literal, pattern and exclusion predicates and the recorded label
writes. The remaining role constraints are edge ownership and the shapes
of edges entering exclusions.

## Reverse reachability inputs

[ReverseProof](Frontend/ReverseProof.lean) extracts [live::index](../../gate-codegen/src/tagged/live.rs).
A successful call adds the current row to the predecessor sets of exactly
the selected destinations and to the seed set of its winner, if any. The outer enumeration supplies
a call per row and the standard membership contract of sorting and
deduplicating its graphic destinations. From these operations Lean
derives coverage of every graphic edge and every winning row.

[Schedule](Frontend/LiveSetProof.lean) follows the enumeration of seed lists.
Skipping an unused plan consumes its index. Each propagated job therefore
has a fresh ID and the seeds for that ID. Both the plain dead-root path
and the tagged tracker proof use this derivation. The outer Rust driver
must still establish the scan and schedule, including that a request for
captures enables its job.

## Sharing capture plans

[PlanGroups](Shared/PlanGroups.lean) proves that the extracted whole-table
test and per-job test agree on which routes request captures. A plan
containing only literal pieces needs no tracker. A capture-using plan
can still use the plain backend when no such rule can win from the root.
[SelectorText.plans](Compose/SelectorText.lean) ties both backends to the same
Rust table passed to the plan writer and recovers its serialized pieces.
This removes the separate plan grammar premise in `Producer.Compiled`.
The input contract requires the table length and requested group numbers
to agree with the route declarations. Resolving names in the replacement
text and applying the expansion to an action remain outside the proof.

## Reading graph check inputs

[GraphInput](Emit/GraphInput.lean) interprets the two closures of
`Graph::check` as checked slice reads. The operation pool contains the
dereferenced slices, and the plan table is the same table that supplies
liveness and the emitted plan pieces. Thus the checked arity of a winner
is its actual group count. The correspondence of the Rust closures and
Arc dereferences with these adapters is trusted.

## Combined request with machine-sized capture offsets

[MachineRequest.requests](Compose/MachineRequest.lean) uses the target `usize`
bound for the tagged register file and cursor. The same request consults
the decoded host and the extracted snapshot methods. This specialization
requires the canonical byte slice and session inputs to fit. An invalid
raw path never needs a selector buffer. These bounds do not restrict
which configurations the compiler theorem quantifies over.

## Replay the generator proofs

Use the environment below and run this command from the repository root.

```sh
CHARON_TOOLCHAIN_IS_IN_PATH=1 ./verification/aeneas/emitter.sh
```

The script extracts the production IAP generator and routing routines
from the working tree into a fresh temporary directory. It needs no site
fixture. It rejects incomplete translations, builds the Lean modules with
warnings as errors and audits the named results for unexpected axioms.
See the [decision contract](../Contract/README.md) for the remaining work.

## One generated native predicate

[The example site](site.nix) puts a forward-authentication policy at index 0,
a finance policy at index 1 and login-only at index 2. For the finance policy,
the authenticated user must be in `ops` or have subject `owner`, and must have
`department = finance`. Only provider 0 is bound.

[Replay](replay.sh) takes `example/policies.rs` from Gate's Nix policy check.
Charon extracts the Rust program and Aeneas translates it to `Policies.lean`.
[The proof](Proof.lean) imports that translation. It does not keep a handwritten
copy of the Rust function.

- `translated_decide` relates the translated function to the [match program](../Native.lean)
  for every policy ID, provider ID and snapshot, including unknown IDs.
- `translated_named` specializes the general correspondence theorem to show
  agreement with the original named condition for a correctly bound session.

The `Reads` assumptions describe two total operations. Subject comparison
must return exact equality. A membership lookup must return whether the
slot contains the value. The live [snapshot adapter](../../src/policy.rs)
implements these operations on borrowed data. Its string and collection
operations remain trusted. The example also assumes the fidelity of Charon
and Aeneas. It does not verify rustc or prove that another generated file
has the same properties.

## Reproduce on x86-64 Linux

The experiment is optional and separate from `nix flake check`. The tested
[Aeneas release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.19-ab0f217)
uses Lean 4.36.0. The repository's regular check uses Lean 4.35.0. Use
the matching release tools and the backend's locked Lean dependencies.

1. Put `aeneas`, `charon` and `charon-driver` from that release on `PATH`.
   Charon reported version `0.1.343` at `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`.
   Use the release's Rust toolchain (`nightly-2026-11-25` with `rustc-dev`,
   `rust-src` and `llvm-tools`).
2. Set `AENEAS_LEAN` to the absolute path of its `backends/lean` directory.
   Make sure `lake env lean` there can import `Aeneas`, including its
   Mathlib dependencies. Use the matching `lean` and `lake` on `PATH`.
3. From Gate's root, run the following with that nightly `rustc` already
   selected and its libraries on the loader path.

```sh
CHARON_TOOLCHAIN_IS_IN_PATH=1 ./verification/aeneas/replay.sh
```

The script builds the fixture, translates in a temporary directory,
recompiles the relevant Gate modules with the backend’s Lean version and
checks the axiom reports of both theorems. The script expects only
`propext`, `Quot.sound` and `Classical.choice`. A change to the example's
behavior must also change the named specification or the proof will fail.
