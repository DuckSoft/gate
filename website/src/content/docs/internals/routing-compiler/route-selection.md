---
title: Route selection
description: How gate-codegen lowers literal and regex routes into a minimized DFA, compiles capture templates, partitions native and table backends, and verifies equivalence.
---

`gate-codegen` compiles each virtual host's routes into a deterministic finite
automaton that selects the winning route—and, when any reachable regex route
reads capture groups, records the exact byte spans—in a single pass over the
canonical path.

## Precedence and normalization (`gate-codegen/src/lib.rs`)

`machine_with` stable-sorts a host's rules while preserving each rule's original
index as its `RouteId`:

1. `Kind::Exact` → `(0, Reverse(0))`
2. `Kind::Regex` → `(1, Reverse(0))` (stable sort preserves declaration order)
3. `Kind::Prefix` → `(2, Reverse(encode(path).len()))` (longest encoded prefix)

Literal paths and `excludePrefix` strings pass through `encode()`, which
percent-encodes non-ASCII bytes as uppercase `%XX` so they match
`CanonicalPath`. Hosts are capped at `MAX_ROUTES = 4096` and
`MAX_STATES = 65_536`.

## Plain route DFA (`gate-codegen/src/automaton.rs`)

When no reachable regex route requires captures (or as the routing coordinate
for the TDFA), `automaton.rs` builds a minimized plain DFA:

1. **Shared literal trie (`Nfa::literal`).** All `Exact` and `Prefix` rules
   share a single anchored trie rooted at node `0` via `Edge::Start`. `Exact`
   rules accept on `Edge::End`; `Prefix` rules ending in `/` accept on
   `Edge::Always`; other `Prefix` rules accept on `Edge::End` or
   `Edge::Bytes(b'/')` (enforcing segment boundaries).
2. **Regex lowering (`Nfa::predicate`, `Nfa::emit`).** Patterns must be ASCII
   and are parsed with `regex_syntax::parse`. Node `0` self-loops on
   `Edge::Bytes(u128::MAX)` for unanchored search. Start/end anchors (`^`, `$`,
   `\A`, `\z`, multiline/CRLF variants) map to `Edge::Start` and `Edge::End`;
   word-boundary assertions (`\b`, `\B`) are rejected (`Error::Unsupported`).
3. **Raw-prefix exclusions (`Nfa::add`).** Each `excludePrefix` string is
   compiled as `\A<escaped(encode(s))>`, matching raw byte prefixes.
4. **Dominance pruning (`Nfa::prune`).** During subset construction, once a
   higher-priority rule accepts with no active or pending exclusions, NFA nodes
   for lower-priority rules are dropped; main nodes of an excluded rule are
   dropped while retaining its exclusion marker.
5. **Determinization, minimization, and verification.** Bytes are grouped into
   equivalence classes from `Edge::Bytes` masks. EOF winners are computed via
   `End`-closure, states are minimized by iterative partition refinement in
   first-occurrence order (keeping start state `0`), and `automaton::verify`
   asserts bisimulation between the determinized and minimized DFAs.

Construction budgets are enforced before allocation: `NFA_NODES = 262_144`,
`NFA_EDGES = 1_048_576`, `SUBSET_WORK = 200_000_000`, and
`MINIMIZE_WORK = 200_000_000`.

## Template compilation (`gate-codegen/src/template.rs`)

`template::compile` validates **every** `Kind::Regex` rule with `Regex::new`
(including unreachable ones) and parses any rewrite, redirect target, or
relative file path containing `$` via
`regex_automata::util::interpolate::string`:

- Resolves named and numeric group references against the regex metadata,
  deduplicating aliases into ordered slot indices.
- Caps total template bytes at `4 MiB` per host and referenced groups at `256`
  per action.
- Preserves literal-only regex replacements (such as `$$1` → `$1` or `$missing`
  → `""`) even when a host uses the plain DFA without a TDFA tracker.

## Native vs. table partitioning (`gate-codegen/src/plan.rs`)

`virtualHosts.<name>.routing.tablePrefixes` controls where execution switches
from native Rust branches to compact lookup tables:

1. `Trie::build` validates each prefix (must start with `/`, no empty/`.`/`..`/
   `_gate` segments, no `?`, `%`, `#`, `\`, or non-graphic ASCII), sorts them
   in a `BTreeSet` so redundant children consume no trie states, and appends `/`
   to non-root hints so `/ap` hands off only after `/ap/` (never on `/ap` or
   `/api`).
2. `plan::partition` forms the synchronous product of the automaton and
   `Stage::{Tracking(usize), Native, Table}` (budget `MAX_STATES * 3`),
   asserting transition commutation with the base automaton.

## Code emission (`gate-codegen/src/emit.rs`)

For plain DFAs (`tagged::compile` returned `Ok(None)`):

- **Native backend:** inlines single-predecessor chains up to depth `12`,
  dispatches shared states in `loop { match state { ... } }`, merges contiguous
  byte arms into inclusive ranges, and assigns the largest destination group to
  `_ =>`. Enforces `SOURCE_LIMIT = 4 MiB`.
- **Table backend:** compresses columns with `CLASS: [u8; 256]`, stores
  pre-multiplied row offsets (`u16` up to 32,768 cells, else `u32`), tags
  terminal states in the high bit, and places the EOF result in the final
  column. Enforces `TABLE_CELL_LIMIT = 4_194_304`.

## Runtime path and capture handling (`src/routing/`)

- `CanonicalPath` (`src/routing/path.rs`) enforces the printable-ASCII invariant
  (`0x21`–`0x7E`) at construction so selectors never re-validate input bytes.
- `Spans` (`src/routing/captures.rs`) stores 0, 1, or 2 optional spans inline
  (`Empty`, `One`, `Two`) with zero heap allocation, and uses a single
  `Box<[Span]>` (`Many`) for 3 or more groups. Offsets are stored as `0` for
  unset and `offset + 1` for present.
- `Captures::new` bounds-checks every span against the canonical path at
  runtime (failing with an internal error rather than falling back).
  `Captures::expand` concatenates `Piece::Text` and `Piece::Group` once, then
  applies `.replace("{path}", self.path)` to the combined result.

## See also

- [Tagged DFA specification](/gate/internals/routing-compiler/tdfa-specification/)
- [Optimizations](/gate/internals/routing-compiler/optimizations/)
- [Routing and precedence](/gate/concepts/routing/)
