# Checking a generated tagged selector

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

This manual target replays the general proof with `leanchecker` and audits
its axioms. The CLI evaluates the proved Boolean predicate for each pair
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
