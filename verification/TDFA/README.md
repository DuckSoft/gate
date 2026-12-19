# Tagged routing proofs

## From a regex program to capture operations

Two threads can reach the same instruction with different capture
histories. Keeping just the first is safe only if the second cannot
succeed when the first fails. Capture writes in Gate never control a
branch. This gives the key invariant for ordered search.

[`compile_correct`](Bank.lean) quantifies over every finite numbered
regex program, every choice of endpoint slots, every byte path and every
initial register bank. The implicit machine has a row for each list of
pending instructions and saved-match bit, with a separate bit for the
start of input. Each transition sees one byte or EOF. Executing its
parallel assignments gives exactly the selected endpoints of the
[backtracking specification](../Spec/Captures.lean).

| Proof | Main step |
| --- | --- |
| [Ordered closure](Ordered.lean) | A branch-local search can revisit instructions explored by earlier branches. After a failed branch, every exit from its visited region is accounted for. This proves that the shared visited set, duplicate successor removal and the cutoff at the first accept preserve the winning capture history. |
| [Explicit stack](Stack.lean) | Fusing the DFS and the successor filter preserves the ordered frontier and its saved match. Omitting the last start is safe when its closure has no consuming or accepting exit. |
| [Anchored restart](Anchor.lean) | A restart away from the beginning has no accepting or consuming exit for every lookahead exactly when the numbered program cannot accept at EOF or advance on any byte there. |
| [Byte interval reuse](Inspect.lean) | If two bytes agree at all tests visited for the first byte, the second byte produces exactly the same pending histories and saved match. |
| [Search](Search.lean) | Apply that invariant to the specification's actual instructions, including epsilon cycles and anchors. Try earlier threads before a fresh start, including the last start at EOF. A saved match suppresses later starts. |
| [Regex acceptance](Language.lean) | A match exists precisely when some starting position has an accepting walk. A shortest walk never needs to revisit an instruction at the same input position. This erases priority only for deciding eligibility. |
| [Pending instructions](Recognize.lean) | One pending set and a bit recording a prior match suffice for acceptance. The empty set still permits a fresh start at EOF. |
| [Symbolic operations](Symbolic.lean) | Project to the requested slots and replace offsets by references to old registers, the current boundary or a missing endpoint. Substituting concrete values commutes with the entire closure. |
| [Register bank](Bank.lean) | Concatenate the thread tuples, then the saved match. Reloading the next row recovers every stored value. Induct over the path to prove `compile_correct`. |
| [Host register layout](Layout.lean) | On an edge, the sum of preceding destination cell counts is exactly the offset of the pattern in the concatenated transfer. At EOF the transfer contains only the saved match. |
| [Selection](Selection.lean) | Read both endpoints for each requested group. Given the winning ID, recover the exact selection, including missing captures, invalid pairs and misses. |
| [Shared graph](Tracking.lean) | Prove that the eventual winning pattern has a tracker at every prior boundary. Trackers for other patterns may disappear. Local row equations allow multiple patterns to share a bank and move to different base indices on each edge. |
| [Materialization](Materialize.lean) | Given those local equations, a route winner and well-paired parser slots, derive the graph-level result with the correct encoding of missing and empty captures. Connect it to the optimization checker. |
| [Endpoint pairing](Pairing.lean) | Derive valid capture projections for every successful match from three possible phases at each instruction for each requested group. |

The [Rust extraction](../aeneas/README.md) connects the slot layout and
several other production routines to these models. The implicit machine
computes each row from its key. The graph theorem specifies what the
builder must establish for every row. Proving that the Rust stack,
anchored-start optimization, interval grouping and interning actually
satisfy these equations remains open. The graph proof alone says
nothing about the formatting or execution of `selectors.rs`.

## Thompson wiring for recognition

[Fragment](Fragment.lean) labels each vertex with the input positions
that can reach it. An edge requires every position that passes its test
to reach the destination. A fragment refines a summary edge when every
closed labelling satisfies the summary, and every labelling satisfying
the summary extends over the fragment's private nodes. This second
direction rules out extra matches.

[Thompson](Thompson.lean) proves both directions for atomic tests,
alternation, concatenation and Kleene star. Each call allocates a fresh
interval of vertex numbers. A loop has a private header and tail. The
header can be reached after any finite number of iterations, including
zero, even when the body can match empty input.

[Repeat](Repeat.lean) lowers a minimum and optional maximum to mandatory
copies followed by bypasses or a private loop. The proof counts iterations
independently of bytes consumed. An empty match can still be one iteration.
It covers all ordered bounds, including zero and equal endpoints.

[Wiring](Wiring.lean) constructs the edge list independently of the
input path. [Predicate](Predicate.lean) adds the root and terminal
self-loops used by Gate's unanchored recognizer. A shared root may
have outgoing edges into other predicates. Foreign edges must stay out
of the root, private nodes and terminal. These results cover the
normalized expression and its edge layout. The translation from Rust's
regex syntax tree to that layout remains a separate obligation.

[Batch](Batch.lean) derives this isolation for an entire sequence of
predicates. Each new predicate allocates a terminal, then its body.
Extensions to the shared literal trie can be interleaved as long as
each new edge enters a newly allocated vertex. This permits outgoing
branches from existing trie nodes and self-loops on new terminals.

## Comparing a generated tagged selector

Gate can merge states, discard registers and switch to a packed table
partway through a path. A correct optimization must preserve the winning
route **and** the byte range of every requested capture, in order. Matching
`/reports/42` with the intended rule and returning `2` would still be wrong.

From the repository root, run

```sh
nix build --no-link -L .#tdfa-proof
```

To [check a configured site](../README.md#check-a-configured-site), build
`system.build.gateWithTdfaCheck` in its NixOS configuration. The checker
runs at build time. The proxy runs the same generated Rust as usual.

## What gets compared

1. [The compiler](../../gate-codegen/src/tagged/mod.rs) exposes a read-only
   view of the graph after construction and before reduction. The
   [exporter](../../gate-codegen/src/tagged/reference.rs) records each row,
   its output at end of input, its transitions and the number of requested
   captures per original route.
2. [The build script](../../build.rs) reads the tagged function bodies back
   from the `selectors.rs` included by Rust. The [decoder](tools/decode.py)
   recognizes the emitted subset of Rust. It expands byte ranges and
   default arms, follows loops and inlined blocks, decodes packed cells
   and connects table entry addresses to native branches. It fails on
   unknown syntax. It receives no correspondence between states.
3. [A producer](tools/certify.py) explores reachable pairs of states.
   Starting with the pairs of output operands at end of input, it works
   backwards through all incoming transfers until no new equality is needed.
   [Lean](Check.lean) checks the proposed invariant against both graphs.

## Why a finite check covers arbitrarily long paths

[The machine model](Machine.lean) represents an absent endpoint as zero
and offset `i` as `i + 1`. At a transition, a fresh value records the
boundary **before** the byte. At end of input it records the full path
length. A terminal row keeps its registers unchanged while consuming
the rest of the path. The theorem `early_return` justifies returning
immediately using `path.len() + 1`.

A frame names a pair of states and equations between their registers.
Either side can also be the constant zero. For example, the optimizer can
represent two equal registers with one cell and remove a third that is
always absent. The equations for that pair are

```text
left[0] = right[0]
left[1] = right[0]
left[2] = 0
```

The [checker](Certificate.lean) checks graph dimensions, register bounds,
route IDs and output arities. It requires the initial frame to relate the
two start states. Both banks start at zero, so all its equations hold.
Every frame must satisfy two conditions.

* If the path ends here, both states return the same route or both miss.
  The equations must imply equality of every pair of output operands.
* For each byte from `!` through `~`, the indicated successor must name
  the actual destinations. Substitute both transfers into the successor's
  equations. The resulting equalities must follow from the current frame,
  two identical fresh values or two zeroes. All reads use the old banks,
  including the two reads in a swap.

Induction on the remaining bytes proves `sound`. Loops can revisit a frame
with different offsets as long as they satisfy the same equations. No bound
on path length or number of loop iterations enters the proof. `normalized`
uses the alphabet theorem for successful path normalization.

The quantifiers in `sound` are important. For **any** input graph `g`,
candidate `h`, arity vector and certificate, acceptance implies
`run g p = run h p` for **every** path `p` over the alphabet. Each
configured build supplies its own graphs. Neither compilation success
nor the existence of a certificate for every legal Nix input follows
from this implication.

## Which results are checked in the kernel

This manual target replays the general proofs with `leanchecker` and audits
their axioms. The CLI evaluates the proved Boolean predicate for each pair
of machines. The producer may suggest a bad invariant or fail to find one.
It cannot make the predicate accept invalid equations for the supplied
machines.

For one [generated fixture](../../gate-codegen/src/tagged/tests.rs),
[Kernel.lean](Kernel.lean) also embeds the decoded graphs and certificate
as closed Lean values. The kernel computes acceptance with `decide +kernel`
and derives a theorem for every input over the alphabet. This example
reduces three states to two and four registers to one. It distinguishes
an empty capture from a missing one and uses the true end of the path
after an early return.

The manual target also exercises the [downloads configuration](../../nix/manual/guides/routing-and-downloads.nix)
with a table below `/docs`. The [mutation tests](tools/mutations.py)
compile changed Rust bodies and run paths that distinguish the outputs.
They test rejection of those changes and of forged certificates separately.

## Limits

* [`checked_dispatch`](Dispatch.lean) requires that the original
  graph implements the ordered route and capture specification and that
  the native policy table has the site's bindings. The equivalence check
  would preserve an error already present in the original graph.
* The graph exporter, function boundaries, Rust decoder, data conversion
  and build tools remain trusted. The concrete theorem concerns the
  embedded values. It leaves Rust execution, host dispatch, template
  expansion and the plain DFA outside its scope.
* The site check counts hosts against Nix and reports skipped plain hosts.
  The producer stops at 8,192 reachable state pairs per comparison.
  Exceeding the limit is inconclusive and fails the checked build.
