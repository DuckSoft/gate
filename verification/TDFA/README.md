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

## Checking the universal TDFA theory

From the repository root, run:

```sh
nix build --no-link -L .#tdfa-theory
```

This elaborates all 23 universal TDFA theory modules (`Machine`, `Certificate`,
`Dispatch`, `Fragment`, `Thompson`, `Predicate`, `Wiring`, `Batch`, `Repeat`,
`Ordered`, `Language`, `Recognize`, `Search`, `Symbolic`, `Bank`, `Selection`,
`Tracking`, `Materialize`, `Pairing`, `Stack`, `Anchor`, `Inspect`, `Layout`),
checks [the axiom audit](Audit.lean), and replays every module with
`leanchecker`.

### Machine equivalence and bisimulation (`Machine`, `Certificate`, `Dispatch`)

[The machine model](Machine.lean) represents an absent endpoint as zero
and offset `i` as `i + 1`. At a transition, a fresh value records the
boundary **before** the byte. At end of input it records the full path
length. A terminal row keeps its registers unchanged while consuming
the rest of the path. The theorem `early_return` justifies returning
immediately using `path.len() + 1`.

[Certificate](Certificate.lean) proves `sound` and `normalized`: for **any**
two graphs `g`, `h`, arity vector, and simulation frame certificate whose
register equations hold on every canonical byte transition (`!` through `~`)
and at EOF, `run g p = run h p` for **every** normalized path `p` of arbitrary
length. [`checked_dispatch`](Dispatch.lean) connects this to route dispatch and
native policy tables, while [the Aeneas proof suite](../aeneas/README.md)
connects `gate-codegen`'s production Rust emitters and compile-time validators
directly to these theorems.
