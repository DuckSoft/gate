---
title: Optimizations
description: Concrete optimization passes, structural validation checks, packed table encoding, and finite equivalence verification in gate-codegen/src/tagged/.
---

When at least one reachable regex route on a host reads capture groups,
`gate-codegen/src/tagged/` builds a tagged deterministic finite automaton (TDFA)
and applies a pipeline of sound, locally verified optimizations before emitting
native or table Rust code. For the formal definitions and proofs behind each
pass, see the [Tagged DFA
specification](/gate/internals/routing-compiler/tdfa-specification/).

## Pipeline overview

```text wrap=false
Plain route DFA A + capture templates
  │
  ├─► 1. Reverse pattern liveness P(q)           (tagged/build.rs::live)
  ├─► 2. Delayed leftmost-first TDFA construction (tagged/build.rs, tagged/search.rs)
  │       └─ Constant byte-interval sharing
  ├─► 3. Backward register liveness + compaction  (tagged/reduce.rs::live, compact)
  │       └─ Local edge equation validation (check_edge)
  ├─► 4. Forward must-equality register sharing   (tagged/sharing.rs, reduce.rs::share)
  │       └─ Optional budget (≤20M work, ≤32 MiB) + check_edge
  ├─► 5. Conservative control-state quotient      (tagged/control.rs)
  │       └─ Seeded by route coordinate π(s), optional budget + full bisimulation check
  ├─► 6. Terminal-row early return detection      (tagged/mod.rs::Graph::terminal)
  ├─► 7. Post-reduction tablePrefixes partition   (plan.rs::partition::<WIDTH>)
  └─► 8. Native branch & packed-table emission    (tagged/emit.rs, tagged/emit/table.rs)
          └─ Column-map & packed-cell round-trip verification
```

## 1. Pattern liveness and interval sharing (`build.rs`, `search.rs`)

- **Reverse reachability (`live`):** computes the set $P(q)$ of capture-using
  regex rules that can still win from route state $q$. Trackers are dropped as
  soon as they can no longer win. If $P(q_0)$ is empty, the host skips TDFA
  compilation entirely and uses the plain DFA.
- **Constant byte-interval sharing:** for each row, instead of running the
  ordered Thompson closure 94 times (once per printable ASCII byte), `search.rs`
  intersects the constant-outcome byte ranges of the route DFA and every visited
  consuming Thompson instruction (`ByteRange`, `Sparse`, `Dense`). Because both
  destination key and parallel transfer are provably constant on the resulting
  interval, the first edge is copied across the entire interval.

## 2. Register liveness and must-equality sharing (`reduce.rs`, `sharing.rs`)

- **Backward liveness (`reduce::live`):** computes the least fixed point of
  logical cells that can reach a finish recipe without being overwritten, then
  compacts each row's register bank (`reduce::compact`).
- **Forward must-equality (`sharing::analyze`):** partitions live cells into
  equivalence classes that hold identical values (including `Unset`) on every
  prefix reaching a row, assigning class `0` to always-unset cells and a fresh
  class to `Boundary` (`Here`). Runs under `Budget::optional` (borrowing at most
  `20,000,000` work units and `32 MiB`); on exhaustion, the speculative sharing
  pass is discarded cleanly and the unshared compacted machine is kept.
- **Translation validation (`check_edge`):** both compaction and sharing are
  validated independently on every edge and every retained cell (including
  non-representatives of shared classes) by checking $L_s(\tau_e(x)) =
  \tau'_e(L_t(x))$. After reduction, each row must have at most
  `MAX_REGISTERS = 256` live physical registers.

## 3. Conservative control quotient (`control.rs`)

`control.rs` merges equivalent TDFA rows after register optimization:

- Seeds the initial partition by the original route DFA coordinate $\pi(s)$,
  avoiding wasted refinement across states that already differ in route
  behavior (for example, long literal chains).
- Refines only non-singleton blocks by `(old_block, register_count, finish,
  remapped_edges)`.
- Runs under an optional budget (`≤20M` work, `≤32 MiB`); if exhausted, the
  partial partition is discarded rather than emitting an unsound merge.
- Upon stability, `quotient()` verifies full bisimulation on every byte of every
  original row.

## 4. Safe early stopping and backend emission (`emit.rs`, `emit/table.rs`)

- **Terminal shortcuts (`Graph::terminal`):** a row returns immediately without
  scanning the remainder of the path only when every printable ASCII byte
  self-loops to the same row with an identity transfer on every live register.
- **Post-reduction partitioning:** `plan::partition::<94>` lifts the reduced
  TDFA with the `tablePrefixes` trie so native and table backends share the
  exact same registers and crossing transfers.
- **Native emission (`emit.rs`):** groups byte arms by complete `Edge`
  (destination + transfer), emits local `loop` blocks for self-edges, uses
  parallel Rust tuple destructuring `(r[j], ...) = (...);` to avoid sequential
  copy hazards, and reconstructs the column map to verify emission.
- **Packed byte-literal tables (`emit/table.rs`):** encodes `(destination,
  op_id)` pairs into a single `static DATA: &[u8] = b"..."` literal using the
  smallest power-of-two cell width (`1`, `2`, `4`, or `8` bytes), with finish
  addresses `>= state_count`, `CLASS: [u8; 128]`, and a `32 MiB` budget
  (`TABLE_BYTES`). Encoding transitions in one byte literal drastically reduces
  `rustc` AST size, compile time, and peak memory compared to tuple arrays.
  Every packed cell is round-trip decoded and checked during compilation.

## 5. Exact finite verification in tests (`relations.rs`, `verify.rs`)

In `#[cfg(test)]`, `relations.rs` implements the 6-bit pairwise relation lattice
(`00`, `01`, `10`, `<`, `=`, `>`) over product graphs, and `verify.rs` pairs
compiled TDFAs against an independent per-rule `Search` recognizer to prove
all-length equivalence (and reconstruct concrete counterexample byte strings via
`witness()` on any injected fault).

:::note[Scope of `verify::check` vs. the specification]
In `gate-codegen/src/tagged/verify.rs`, `verify::check` asserts cross-machine
endpoint equality ($\{00, =\}$) against the independent `Search` recognizer and
caps product graphs at `8,192` states (`assert!(keys.len() < 8192)`), relying on
`Search` well-formedness rather than separately asserting intra-group
`{00, <, =}` bounds. Additionally, `Error::Automaton` currently reports the
budget name and limit (omitting per-rule attribution and observed demand), and
`explain()` emits the generic `tablePrefixes` hint even on `tagged table bytes`
overflows.
:::

## See also

- [Tagged DFA specification](/gate/internals/routing-compiler/tdfa-specification/)
- [Route selection](/gate/internals/routing-compiler/route-selection/)
- [Performance characteristics](/gate/internals/performance/)
