# Gate · Single-pass routing with exact submatches

**Design for [issue #12](https://github.com/peigongdsd/gate/issues/12) · 13 December 2026 · baseline [Gate v0.4.0](https://github.com/peigongdsd/gate/tree/v0.4.0)**

Gate already compiles a host's routing rules to a deterministic finite automaton (DFA). In [v0.4.0](https://github.com/peigongdsd/gate/blob/v0.4.0/src/routing.rs), a winning action using regex captures triggered a second search of the path. The tagged DFA (TDFA) selects the route and records exactly the byte ranges its action needs in a single forward traversal of the canonical path.

**Decision.** Keep Gate's route DFA. Equip it with ordered regex search states and parallel assignments to offset registers. At build time, merge prefixes whenever they have the same pending instructions in the same order, the same saved-match flags, and the same routing and anchor context. Let the registers carry differences in capture history. Compile the resulting machine to either native branches or tables, using the existing Nix settings.

This changes two choices in the [earlier study](https://github.com/peigongdsd/gate/tree/6146030f9860a26c12066bff056c5a8a82ed371d). Register equality and participation leave the control-state key. The optimizer maintains equality classes. The independent test checker tracks pairs of offsets. Both avoid enumerating complete capture histories. The tradeoff is explicit. A shared state may require more live registers and a representation for a missing offset. Both costs need measurement.

## 1. Three different decisions

Consider a host with this single pattern and a template reading group 1.

```text
(?i)^(/cache/files.*)(/.*)
```

| Prefix read so far | Group 1 if the input ends here | Why |
| --- | --- | --- |
| `/cache/files` | No match | The second group needs a slash. |
| `/cache/files/` | `[0,12)` | The second group can start at byte 12. |
| `/cache/files/a` | `[0,12)` | A later split is still possible. |
| `/cache/files/a/` | `[0,14)` | The first greedy repetition takes the earlier slash. |
| `/cache/files/a/b.json` | `[0,14)` | The last viable split stays at byte 14. |

After the first trailing slash the route is certain, but returning its current capture loses `/a`. In contrast, for `^/v[0-9]+(/doc/.*)` on `/v12/doc/x`, after `/v12/doc/` the answer for every remaining suffix is `[4,n)`, where $n$ is the length of the **whole** path. The endpoint varies, yet the recipe is already final.

We therefore ask three separate questions.

1. **Which route wins?** Gate has a total priority order across routes.
2. **Which run wins inside that regex?** Rust uses ordered, leftmost-first matching.
3. **Can we stop reading?** The answer for every suffix must follow from the current registers and the full length.

## 2. What must be preserved

### Input and route order

Let $\Sigma=\lbrace 33,\ldots,126\rbrace$ and let $p\in\Sigma^{\ast}$ have length $n$. Boundary $i$ is just before byte $p_i$ for $i<n$, and boundary $n$ is EOF. Positions are byte offsets. This alphabet contains every output of [Gate's canonicalizer](../src/routing/path.rs), including percent escapes, plus some strings it rejects. Proving the claim on this larger language is conservative. The empty string is a useful proof case. Only the canonicalizer may admit production paths. The query stays separate.

Use the host's original route indices as IDs. Let $E$ be [Gate's encoding](../gate-codegen/src/lib.rs) of non-ASCII literal bytes. Write $u\preceq p$ if $u$ is a raw byte prefix of $p$. Rule $r$ is eligible when no encoded exclusion is a raw prefix and its main predicate holds.

| Rule | Main predicate | Rank, smaller wins |
| --- | --- | --- |
| Exact | $p=E(r.\mathrm{path})$ | $(0,0,r.\mathrm{id})$ |
| Regex | Rust search succeeds anywhere in $p$ with the declared anchors | $(1,0,r.\mathrm{id})$ |
| Prefix | $u=E(r.\mathrm{path})\preceq p$ and either $u=p$, $u$ ends in `/`, or the next byte is `/` | $(2,-\mathrm{len}(u),r.\mathrm{id})$ |

Let $W(p)$ be the eligible ID of least lexicographic rank, or **miss** if none exists. Thus an exclusion `/ap` also suppresses `/api`, while a location prefix `/ap` does not match `/api`. With just patterns `b` then `a` on `/ab` the first pattern wins, even though `a` occurs earlier. A single ordinary leftmost-first search across all patterns would get this wrong.

### Outputs

Let $G_r$ be the ordered list of distinct, valid group indices read by route $r$'s action, in order of first mention. Let $C_r(p,g)$ be the result of calling `captures(p)` on the locked regex for group $g$, projected to **missing** or **present** $[l,h)$ with $0\le l\le h\le n$. A present empty group $[i,i)$ differs from a missing group. Group zero denotes the actual match, which can be a strict substring of $p$.

The normative result is

```math
\mathrm{Spec}(p)=
\begin{cases}
\mathsf{Miss} & W(p)=\mathsf{miss},\\
\mathsf{Hit}\bigl(r,(C_r(p,g))_{g\in G_r}\bigr) & W(p)=r .
\end{cases}
```

For an empty group list the vector is empty. Equality means the same route, slot order, participation and exact endpoints. Comparing rendered strings would miss errors on repeated substrings. If a route wins and its required match cannot be recovered, compilation must fail. A malformed result at runtime is an internal error and cannot trigger a different route.

### Template semantics

[Build the site and fixture](../build.rs) from the same route order. Extract only the optional proxy rewrite, redirect target or relative file path for each action. Validate **every** regex against the locked library, including unreachable ones. Keep the current Gate syntax restrictions. The [lockfile](../Cargo.lock) here selects `regex 1.13.2`, `regex-automata 0.4.19` and `regex-syntax 0.8.12`. Verify feature and syntax parity between the build graph and the test oracle on upgrades.

Use the library's [replacement parser](https://docs.rs/regex-automata/latest/regex_automata/util/interpolate/fn.string.html) to record literal runs and group references for regex templates. Resolve names and indices through the pattern's metadata, bounds-check indices, map each valid group to its two actual Thompson slots and deduplicate aliases. No replacement, an empty replacement and a replacement with only literal text are three separate cases. On literal routes every dollar is ordinary text.

| Regex template, group 1 named `id` | Plan |
| --- | --- |
| `/$id/${1}.js` | `"/"`, slot 0, `"/"`, slot 0, `".js"` |
| `$1a` | Unknown name `1a`, emit nothing |
| `${1}a` | Slot 0, then `"a"` |
| `$$1` | Literal `"$1"`, zero slots |
| `$0` | Both endpoints of the whole match |
| `$missing` | Empty replacement, zero slots |

Expansion concatenates runs and captured slices, with missing groups contributing the empty string. This reproduces [`Captures::expand`](https://docs.rs/regex/latest/regex/struct.Captures.html#method.expand) by induction over the parser's events. Captured dollars are data. Then apply [Gate's single `{path}` replacement](../src/routing/captures.rs) to the **concatenated** result. For `^/(pa)$` on `/pa` the template `/dst{${1}th}` becomes `/dst{path}` and then `/dst/pa`. Replacing inside individual pieces would miss the token.

Equivalently, if $(t_1,\ldots,t_m)$ is the plan in order, write $V_p$ for literal text or the selected slice, and let $V_p$ of a missing group be the empty string. The action sees

```math
\mathrm{ReplacePath}\left(V_p(t_1)\cdots V_p(t_m),p\right).
```

For example, `$$1` as a regex replacement yields `$1` even on a host with a plain selector. The same template on a literal route yields `$$1`. Storing the action plan independently of the presence of a tracker preserves this distinction.

## 3. The machine

Think of a row as a finite control location with a typed tuple of arguments. At boundary $i$ each argument is a member of

```math
D_i=\{\bot\}\cup\{0,\ldots,i-1\}.
```

Here $\bot$ denotes an unset endpoint. In particular $D_0=\lbrace \bot\rbrace$. Give row $s$ a finite ordered set of register names $X_s$. A valuation $\rho$ assigns an element of $D_i$ to each name. The only primitives are

| Context | Admissible operands | Interpretation |
| --- | --- | --- |
| Byte transition at $i$ | `Unset`, `Old(x)`, `Here` | $\bot$, $\rho(x)$, $i$ |
| Finish | `Unset`, `Old(x)`, `End` | $\bot$, $\rho(x)$, $n$ |

For each $s$ and $b\in\Sigma$ there is exactly one edge to $t$ with a transfer

```math
\tau_{s,b}\colon X_t\longrightarrow X_s\cup\{\bot,\mathsf{Here}\}.
```

The transfer is indexed by **destination**. Extend $\rho$ to read constants.
For every $y\in X_t$, compute the following assignments simultaneously.

```math
\rho'(y)=\widehat{\rho}_i(\tau_{s,b}(y)).
```

Every value in $\rho'$ belongs to $D_{i+1}$. No edge reads the new bank. With old bank `[5,4]` at $i=6$, the transfer `[Old(1), Here, Old(0)]` must produce `[4,6,5]`.

Each row has a finish $F_s$ consisting of a miss or a route ID and one pair of finish operands per requested group. Two unset endpoints mean missing. Two ordered, defined endpoints mean present. Any other pair is invalid. EOF evaluates the finish without consuming a byte. The distinction between `Here` and `End` is essential when returning early.

**Restriction that makes the proof possible.** The next row depends only on the row and input byte. No guard, priority comparison or arithmetic uses a register value. The only producer of a new position is the current boundary. A later extension with backreferences, offset tests or offset arithmetic would need a new proof.

### A complete small machine

Take one rule `^/(a)?b+$` with only group 1 requested. The following is a valid reduced machine. Its row names are illustrative. The start row is $S$. All unlisted byte transitions go to a dead row with no registers. The dead row loops to itself. Only $B$ returns a hit at EOF.

| Source | Byte | Destination | Parallel assignment |
| --- | --- | --- | --- |
| $S$ | `/` | $P$ | Empty |
| $P$ | `a` | $A(x)$ | $x'=\mathsf{Here}$ |
| $P$ | `b` | $B(l,h)$ | $(l',h')=(\bot,\bot)$ |
| $A(x)$ | `b` | $B(l,h)$ | $(l',h')=(x,\mathsf{Here})$ |
| $B(l,h)$ | `b` | $B(l,h)$ | $(l',h')=(l,h)$ |

At EOF in $B$, read $(l,h)$. On `/abbb` the `a` saves 1, the first `b` closes the group at 2 and the remaining bytes preserve `[1,2)`. On `/bb` the same row returns missing. Its possible endpoint relationships are exactly $\lbrace 00,<\rbrace$ in Section 7. The row is ineligible for early return because appending `x` changes a hit into a miss.

## 4. Building finite control

### Keep only patterns that could still win

Let $A=(Q,q_0,\delta,w)$ be [Gate's existing route DFA](../gate-codegen/src/automaton.rs) restricted to $\Sigma$. Its output $w(q)$ answers the EOF question. For $T=\lbrace r:G_r\ne\varnothing\rbrace$ compute

```math
P(q)=\{r\in T:\exists v\in\Sigma^{\ast},\ w(\delta^{\ast}(q,v))=r\}.
```

Equivalently, compute the **least** fixed point

```math
P(q)=(\{w(q)\}\cap T)\cup\bigcup_{b\in\Sigma}P(\delta(q,b)).
```

Seed EOF winners and propagate backwards. Iteration by suffix length proves the equality. On an edge $q\to q'$ we have $P(q')\subseteq P(q)$ by prepending the byte. All potentially winning patterns start at the beginning of the input. A discarded pattern can never need to be restarted. If $P(q_0)$ is empty, retain the original plain selector. Still apply any precompiled literal replacement plans.

**Why starting a tracker late fails.** Suppose the first pattern is `^/a` with exclusion `/abc`. The second is `^/(a.*)$` with replacement `$1`. At `/ab` the first wins if the input ends. At `/abc` it is excluded, and the second wins with `[1,4)`. The second tracker must already have recorded boundary 1. $P(q)$ protects this history even while another rule is ahead.

### One ordered search per retained regex

Use one forward, capture-enabled Thompson graph per pattern. Its ordered splits encode alternative and greedy or lazy preference. Follow the locked compiler's lowering of nullable repetitions. For example, replacing its treatment of a nullable star with a naive loop can alter first-visit order. Gate's existing routing graph discards capture writes and branch order, so it cannot supply this information.

We specify a delayed closure in the spirit of [Trofimovich's TDFA with lookahead](https://arxiv.org/abs/1907.08837). The compatibility target is the leftmost-first operation of the [Rust PikeVM](https://docs.rs/regex-automata/latest/regex_automata/nfa/thompson/pikevm/struct.PikeVM.html). Only final group spans are observable. We do not retain a history of every iteration.

At boundary $i$ each search has an ordered list $L$ of pending program counters with their own requested endpoints, and an optional saved match $M$ with its endpoints. Pending counters have yet to take the closure at $i$. All pending work outranks $M$. Initially the list is empty and the saved match absent.

### Boundary operation

For a real byte or EOF, process one pattern as follows.

1. Take the pending list in order. If there is no saved match, append a fresh thread at the graph's **anchored entry** with all slots unset, including at EOF. For a graph known to be start-anchored, seed only at zero. The entry means “try at this boundary”. The graph's actual start assertions still inspect the absolute start flag. This rule implements the whole unanchored search.
2. Explore the seeds in order by depth-first traversal of non-consuming instructions. Mark a counter on first entry, with one visited set per pattern and boundary shared by all seeds. Skip later visits. Visit the first alternative first. Each alternative inherits its own copy of the incoming tag expressions.
3. At a capture write, update that endpoint to `Here` on a byte or `End` at EOF. Ignore writes to unrequested endpoints. Start assertions test $i=0$, end assertions test EOF. Both hold on the empty string. The alphabet excludes CR and LF, so the admitted multiline and CRLF variants reduce to these same tests. Preserve the current rejection of unsupported assertions.
4. At a consuming instruction, append the matching successor and its current tags to the next pending list. Process no instructions of that successor until the next boundary. Keep the first occurrence of a duplicate successor. At EOF every consuming instruction fails.
5. At the first accept, replace $M$ by that thread's tags and end this pattern's traversal. All earlier successful consuming successors remain pending. Lower-priority choices disappear. If there was no new accept, keep the old $M$ unchanged. A failure discards only its own branch.

After a byte the next list and saved match describe the next boundary. At EOF return the resulting $M$. For compilation run the byte operation only for trackers in $P(q')$ and the EOF operation only for the winner if tracked. A winning tracker without a result is a compilation error. Never combine explicit seeding with the graph's implicit unanchored restart loop.

**Sharing a byte transition during construction.** Fix a row and take the first unprocessed byte $b$. Start with the interval from $b$ to the end of the alphabet. Intersect it with the initial run of bytes that have the same route successor $q'$ and the same successor at each visited consuming instruction. Failure counts as a distinct outcome. In a sparse transition list the run ends at the end of the matching range or just before the next range in a gap. For a dense transition list compare successors directly. Process EOF separately.

For every byte in that interval, $P(q')$ is identical. The ordered closure visits the same instructions because the current traversal never follows a consuming successor until the next boundary. Assertions on real bytes depend only on the start flag. Consequently each append, duplicate suppression, tag write and saved match agrees, in order. Both the destination key and its entire parallel assignment are constant on the interval. This proves that copying the first edge across it gives the same full row as evaluating each byte independently. Equality of the winning route alone would be insufficient.

**Example of a saved match.** For `^/(abc|a)` the prefix `/a` has two competing futures. At the following `b`, the first branch consumes the byte and the second accepts with group 1 equal to `[1,2)`. Both facts must survive. On `/abx` the first branch fails and the saved answer wins. On `/abc` it succeeds at EOF and replaces the saved answer with `[1,4)`. Taking the first accept immediately or forgetting it on the next byte each fails one case.

### Where the finite states come from

Erase all endpoint values from these searches. The key of a row is precisely

```math
s=\left(q,\ [i=0],\ \bigl(L_r^{\mathrm{pc}},[M_r\text{ exists}]\bigr)_{r\in P(q)}\right).
```

Use increasing route ID, pending order and fixed endpoint order. A **logical cell** is an endpoint of one pending thread or saved match. The initial row has zero cells. To derive an edge, give every source cell its own formal name and execute the boundary operation on these names. Each destination cell ends up with exactly one old name, `Unset` or `Here`. Record those expressions as its transfer. Intern the destination by its key alone. To derive the finish, execute EOF with `End`. Different incoming edges can supply different transfers to the same row.

For example, take `^/(?:x(a)|y(b))/.*$` with both groups requested. After `/xa/` or `/yb/` the search can be at the same common suffix. The two logical pairs carry respectively `([2,3), missing)` and `(missing, [2,3))`. The future instructions coincide. Deciding participation by inspecting the row alone would be wrong. A saved-match flag remains part of control even when all of its requested groups happen to be missing.

In that example the logical bank can need four cells for the two pairs. Although only one pair participates per path, a single pair cannot represent both groups without additional control or a discriminator. The earlier design could split these histories into different rows and use two offsets in each. Thus reducing control duplication does not imply a smaller register bank.

**Finite bound.** For pattern $r$, let $m_r$ be its number of counters and $k_r$ its number of requested groups. A list contains distinct counters. There are at most $B(m)=\sum_{j=0}^{m}m!/(m-j)!$ such lists. Thus

```math
|S|\le 2\sum_{q\in Q}\prod_{r\in P(q)} 2B(m_r),
\qquad
|X_s|\le\sum_{r\in P(q)} 2k_r(m_r+1).
```

The empty product is one. These are loose termination bounds. Neither positions nor their equality partitions occur in the key. The graph can still be exponentially large. Intern only reachable rows and enforce construction budgets before allocation.

## 5. Proof of the construction

**Lemma 1 · Ordered search.** On the same ordered Thompson graph, the boundary operation gives the same final captures as a leftmost-first Pike search with the same start policy.

*Proof.* At one boundary, list the first visits to consuming and accepting instructions in the order generated by ordered closure. A consuming instruction contributes its successor exactly when its byte test succeeds. The first accepting instruction cuts off the rest of this list. The surviving successors therefore describe exactly the alternatives preferred over this accept. A previous accept is a fallback behind all current alternatives. If any current alternative accepts, it is preferred over that fallback. If all fail, the fallback is the answer. No later start can beat an existing accept.

The usual Pike search takes the next closure in successor order immediately. Delaying that closure until the next boundary preserves its seed order, first visits, assertion inputs and branch-local writes. Appending the new start last has the same effect as taking its closure after the carried successors with their visited marks intact. Duplicate successor seeds cannot add a first visit. Within a boundary, marking on entry also fixes the semantics of nullable cycles. This argument follows the ordered graph's first-visit rule, without assuming a least path among infinitely many empty iterations. At EOF there are no surviving consumptions, so the last saved answer is final. Induction from the empty list proves the claim.

**Lemma 2 · Erasure commutes with stepping.** The successor key and the sources of all its endpoint values depend only on the source key and the next input symbol or EOF.

*Proof.* Traverse the ordered operation, labelling each visited instruction with a tuple of formal sources. A split duplicates a tuple. A write replaces one component by the boundary symbol. A fresh start creates the all-unset tuple. Acceptance saves a tuple. A prior fallback is copied as is. All choices, including first visitation and seeding, inspect only the control information. Substituting any concrete valuation before these operations gives the same tuples as substituting afterwards. This also proves that projection to requested slots commutes with stepping. In particular a skipped subgroup in a later repetition retains its earlier writes when the graph does so.

**Theorem · Selector correctness.** Suppose $A$ implements the route order of Section 2 and the chosen Thompson graph implements the locked engine's captures on $\Sigma^{\ast}$. For every host that compiles within budget and every $p\in\Sigma^{\ast}$, the constructed machine returns $\mathrm{Spec}(p)$.

*Proof.* After a prefix $u$, maintain the following invariant.

- The route coordinate equals $\delta^{\ast}(q_0,u)$ and the start flag equals $[u=\epsilon]$.
- For every $r$ in the current $P(q)$, substituting the register bank into the row recovers its ordered pending list and saved answer on $u$, immediately before the next boundary closure.

Initially both claims hold. The routing edge preserves the first. Every tracker required after a byte was already present before it by the suffix property of $P$. Lemma 2 and the simultaneous transfer preserve the second. At EOF $w(q)$ supplies $W(p)$. Every tracked winner belongs to $P(q)$ by the empty suffix. Lemma 1 supplies its actual match and Lemma 2 projects exactly its required groups. Misses and empty vectors follow directly. This proves the theorem.

The two assumptions have different checks. Section 7 can independently discharge route precedence against individual rule predicates. Equivalence with Rust's public regex API also depends on parsing, Thompson lowering and library optimizations. The graph proof alone cannot certify those components. Keep the locked library as a differential oracle.

## 6. Reduction with a checkable invariant

### Keep exactly the cells read by a possible future finish

Let $R_s$ be the old cells mentioned by $F_s$. Compute the least fixed point

```math
U_s=R_s\cup\bigcup_{e:s\to t}\bigl(\tau_e(U_t)\cap X_s\bigr).
```

With $R_s$ at depth zero, a cell is included by depth $d$ precisely when some suffix of length at most $d$ can transmit that cell to a finish without overwriting it. The base case is $R_s$. Prepending one edge proves the step. Project each edge onto the live destination cells and rename its reads using the **source** row's numbering. Every retained read exists by the equation. Constants need no source cell.

### Share cells only when equal on every history

A register represents an equivalence class of live cells. Two cells share a register only when their values agree on **every** prefix reaching that row. Include $\bot$ as a distinguished value. Only cells always equal to $\bot$ can disappear as constants. Two sometimes-absent cells may share a register if their presence and offsets always agree.

[Forward analysis](../gate-codegen/src/tagged/sharing.rs) starts at the empty bank. A reached row with no cells still propagates its edges. On an edge $e:s\to t$, give the current byte position a fresh class. Every old position is strictly smaller. The edge proposes the relation

```math
x\sim_e y \iff \tau_e(x)\sim_s\tau_e(y), \qquad \tau_e(\bot)=\bot.
```

Use this partition on the first arrival at $t$. On each later arrival intersect it with the existing partition, then requeue $t$ only if some class split. Number the classes in first-occurrence order with zero reserved for absence. Pullback along a fixed transfer commutes with intersection. Induction on path length therefore computes equality on all reaching histories when the worklist empties. There are finitely many first arrivals and strict splits.

### Check every projection with the same local argument

Both liveness and sharing supply a [layout](../gate-codegen/src/tagged/reduce.rs) $L_s$ mapping each retained old cell to a new cell or $\bot$. Extend $L_s$ by fixing constants and the boundary. The invariant after any prefix is that reading a retained cell in the old bank gives the same value as reading its image in the new bank. For each edge $e:s\to t$ and **every** retained destination cell $x$, check

```math
L_s(\tau_e(x))=\tau'_e(L_t(x)).
```

Here $\tau'_e$ is the proposed parallel transfer, extended to fix absence. A live destination reading a discarded source is an error. The check also covers nonrepresentatives of a shared class. Both start banks are empty, so the equation proves the invariant by induction. Renaming all final operands through $L_s$ then preserves every observation. These equations check the actual transformation without trusting the proposed equivalence classes. This specializes the idea of [translation validation by register equations](https://xavierleroy.org/publi/validation-regalloc.pdf) to Gate's restricted transfer language.

### Share rows and bytes conservatively

Retain the original route coordinate $\pi(s)$ during register projection. [State reduction](../gate-codegen/src/tagged/control.rs) starts with the partition by $\pi$. Within each nonsingleton block, refine by the old block, register count, full finish, and for each byte the pair of transfer and destination block. Including the old block makes the sequence monotone. At stability verify the row map $h$ on every byte of every original row, including singletons. The start maps to zero, arities and finishes agree, and

```math
h(\delta(s,b))=\delta'(h(s),b), \qquad \tau_{s,b}=\tau'_{h(s),b}.
```

Induction on the remaining suffix proves equal observations. Preserving extra route distinctions can cost a merge. For a chain of 1,503 distinct route states it avoids all repeated refinement. [Borsotti and Trafimovich, sections 3.3–3.4](https://re2c.org/2022_borsotti_trofimovich_a_closer_look_at_tdfa.pdf#page=13) discuss why register optimization comes first and why transition operations matter.

An intermediate partition is only a conjecture. A difference in a successor may take several rounds to reach its predecessors. The regression in [tests.rs](../gate-codegen/src/tagged/tests.rs) covers an incorrect merge that moves an empty capture from $[2,2)$ to $[0,0)$. Comparing only the expanded text would miss it.

On tagged hosts enumerate the whole alphabet initially. Even the byte classes of the original route DFA can be too coarse. For `^/(a)?[ab]*$` the first `a` and `b` can lead to identical residual route languages while group 1 participates only on `a`. Group byte columns only after proving equality of destination **and** transfer for every relevant row.

## 7. Exact finite verification

The test suite includes a translation check on bounded fixtures. It answers whether two finite machines of Section 3 agree on **all lengths**. It is also a way to check an optimization without trusting the optimizer's own equality decisions.

### 7.1 Six possible observations

Form the reachable synchronous product of the two control graphs, pairing transitions on the **same byte**. At a product row give the two banks disjoint names and add a constant $\bot$. For each ordered pair of names $(x,y)$ keep a set of possible relationships.

| Symbol | Values of the pair |
| --- | --- |
| $00$ | Both unset |
| $01$ | Left unset, right defined |
| $10$ | Left defined, right unset |
| $<$ | Both defined, left smaller |
| $=$ | Both defined and equal |
| $>$ | Both defined, left greater |

Let $H_v(x,y)$ be this set at product row $v$. The intended meaning is the union of the observations over **all prefixes reaching $v$**. For a single graph the same calculation uses just one bank.

Start with empty sets everywhere, then insert $00$ for every initial pair. Propagate by union along each product edge once its source has facts, repeating to a fixed point. For each destination pair look up its two sources in the respective parallel transfers. Extend transfers to keep the constant $\bot$ unchanged.

- For two old sources, including $\bot$, take their previous set.
- For two fresh sources take $\lbrace =\rbrace$.
- For an old $x$ and a fresh boundary take $01$ if $00\in H_v(x,x)$ and take $<$ if $\mathord{=}\in H_v(x,x)$. Include both when both are possible.
- For fresh followed by old take the converse, exchanging $01$ with $10$ and $<$ with $>$.

The fresh value on an edge is `Here`. At a finish apply the same rule with `End`. All stored defined positions are strictly smaller than the boundary. Use the rule only at reachable rows. An empty set at an unreachable row proves nothing.

**Exactness lemma.** The least fixed point gives exactly the possible observations of each pair.

*Proof.* After propagation over prefixes of length at most $d$, consider appending byte $b$. Every prefix reaching the source row admits the same outgoing edge on $b$. For two old sources, the observation is transported unchanged from one predecessor pair. For a fresh source, only the definedness of the other operand matters, since freshness gives strict order. This is supplied by one diagonal pair. Two fresh sources coincide. In every case a propagated observation has a concrete witnessing prefix followed by $b$, and every extended prefix contributes its observation. The base case is the initial valuation. Taking the union over all finite $d$ proves both inclusions.

The reason pairwise information suffices is quite specific. Each output pair reads at most one predecessor pair. There is no need to combine facts about independent pairs that might have come from incompatible histories. The argument would fail for a branch on register equality. If verification were restricted to a smaller input language, its automaton would have to participate in the product.

### 7.2 What the checker must prove

Check every reachable product row at EOF. Reaching the row is enough to justify taking EOF there.

1. Both machines report the same route or both miss. Compare output lists in the same original group order.
2. For a start and end of one group the relation must be contained in $\lbrace 00,<,=\rbrace$. This proves joint absence or an ordered, present range. For group zero require $\lbrace <,=\rbrace$ as the allowed set. The register invariant already supplies the upper bound $n$.
3. For corresponding endpoints across machines the relation must be contained in $\lbrace 00,=\rbrace$. This simultaneously proves matching participation and exact byte positions.

These tests are necessary and sufficient for well-formed equal results. A failure is witnessed by a finite input. Keep the first derivation of a rejected fact, following predecessor pairs or diagonal facts back to the initial row. For a purely structural failure use the recorded reachability path. Report the bytes, rule, slot, expected and actual ranges. A witness over the larger alphabet may lie outside Gate's canonical paths.

There are at most $6\sum_v d_v^2$ individual facts for $d_v$ names including $\bot$. A bit set per pair suffices. Propagate only newly added facts, or demand only the pairs read at finishes and their predecessor dependencies. Budget product rows, pair storage, edge visits and witness storage separately. A large control product can still dominate this bound. Budget exhaustion is **inconclusive** and never a certificate of equality.

### 7.3 Check precedence one rule at a time

A single reference DFA with all capture histories would be expensive and too similar to the compiler. Instead, for each original rule $r$ separately, pair the candidate with an independent recognizer for $r$ including its own raw-prefix exclusions. For regexes use the ordered graph's **unanchored** entry once, with a persistent accepting thread behind the higher-priority continuations. At the first accept retain that thread with frozen tags after the surviving preferred successors. Subsequent visits to the accepting instruction write nothing. The restart prefix is part of the graph and sits behind earlier attempts. This is the alternative construction studied in issue #12. Keep a separate closure implementation. For literals use direct prefix or equality recognizers. No checker may discard a rule just because the candidate thinks it cannot win.

Let $c$ be the candidate's EOF result projected to the ID, $B_r$ the independent eligibility bit, and assign infinite rank to a miss. Require a valid ID or a miss and, for every $r$,

```math
(c=r\implies B_r)
\quad\land\quad
(B_r\implies \mathrm{rank}(c)\le\mathrm{rank}(r)).
```

The first implication prevents a spurious winner. The second rules out both a missed rule and a lower-priority winner. Total order gives exactly $W$. This argument also covers a host with no rules once the ID range check is imposed. When $c=r$, apply the span tests of Section 7.2 to the requested groups of that rule.

Thus the checker can catch exclusion and priority mistakes independently of the existing route minimizer. Both regex constructions still depend on the same Thompson compiler. The separate concrete oracle must use `Regex::is_match`, `Regex::captures` and `Captures::expand` from the locked crate on the original source strings.

**A checkable certificate.** A verifier may accept a supplied family of relation sets if it contains the initial facts, is closed under every reachable edge transfer and satisfies every EOF obligation. By induction it contains all concrete observations. Extra facts can prevent certification but cannot justify an unsound equality. Use the least fixed point and record derivations for a complete decision with concrete failure witnesses. For the sharing pass in Section 6, equality on every prefix is precisely containment in $\lbrace 00,=\rbrace$, an equivalence relation on the live cells of a reachable row.

### 7.4 A small verification trace

Suppose a stored start $x$ is already defined at boundary $i$, and a loop must preserve it. Pair a correct loop with a faulty loop that overwrites the start with `Here`. Before the edge the cross-machine start pair has observation $=$. After the edge the old start and $i$ have observation $<$. If EOF reads these starts, the equality test immediately fails. If both starts are later overwritten before any possible finish reads them, the difference is unobservable and equality of outputs is still possible. This is why the final comparison is at the outputs.

## 8. Safe stopping and code generation

### A terminal row is a statement about every suffix

For a reachable configuration $(s,\rho)$ after $u$, write $\mathrm{run}(s,\rho,u,v)$ for continuing over $v$ from absolute boundary $|u|$ and then finishing. Early return at that point is correct precisely when

```math
\forall v\in\Sigma^{\ast},\qquad
\mathrm{run}(s,\rho,u,v)=F_s(\rho,|u|+|v|).
```

For a static row shortcut require this on **every** history reaching the row. Here $|u|+|v|$ is the original path length available to the selector.

For the first implementation certify only rows where every byte goes to the same row and copies every live register to itself. An induction on the suffix leaves the configuration unchanged and proves the formula. This test is sufficient and deliberately conservative. A constant winner, a fixed destination with writes or a self-loop on only some bytes is insufficient.

There is an exact independent check for an entire proposed shortcut pass. Model each early-return row as a row with identity self-loops on all bytes, retaining its finish with `End`. This virtual execution consumes the remaining suffix without changing observable state. Equivalence to the unoptimized graph by Section 7 proves the shortcut pass correct, including paths that stop before a table boundary. The runtime can return immediately. No suffix iteration is needed.

### Native, table and mixed execution

Keep [the current prefix trie](../gate-codegen/src/plan.rs) as a second finite coordinate **after** reduction. Each lifted edge advances the trie and the TDFA on the same byte, preserves the entire transfer, and leads to the lifted destination. Erasing the trie coordinate is a step-for-step simulation. All finishes and arities must agree with their projections.

| Hint | Path | Required execution if no earlier certified stop |
| --- | --- | --- |
| None | Any | Native |
| `/` | Any | Table from row zero and absolute index zero |
| `/ap` | `/ap` | Native finish at EOF |
| `/ap` | `/api/x` | Native, because `i` does not complete the hint |
| `/ap` | `/ap/x` | Native consumes byte 3, the second slash. Table starts at index 4. |

With `^(/ap/)(.*)$` on `/ap/x`, group 1 is `[0,4)` and group 2 is `[4,5)`. With `^(/ap/.*)$` the output spans the handoff. With `^(/ap)(/.*)$` the crossing slash itself records boundary 3. All three must agree in every backend.

Both backends consume the same graph. Each step consumes one byte and applies its parallel transfer exactly once before the destination can return. Both use [the same Rust tuple assignment](../gate-codegen/src/tagged/emit.rs). Only copies from the same physical slot can be omitted. A clear must write zero even when that slot was previously unused.

- Native branches group by the complete edge. A self-edge can repeat the current block after executing its assignment. This local loop still consumes every byte. A terminal shortcut additionally requires an identity loop on every byte.
- [Packed tables](../gate-codegen/src/tagged/emit/table.rs) store pairs of destination addresses and program IDs in a little-endian byte literal. Each row ends with an EOF cell. Addresses below the cell count identify row starts. Higher addresses identify finish recipes. Program zero denotes an identity on the destination slots. All other programs dispatch to generated assignments. The byte width is fixed per host. Decoding the table requires no runtime file.
- On a handoff, the native branch executes the crossing transfer, then passes the full path, absolute next index, destination address and bank to the table. A finish address can return immediately with the updated bank.
- The compiler reconstructs the native column map, decodes every packed cell and checks the symbolic destination tuple. Compiling and executing the emitted Rust separately tests the formatting and dispatch code. The composing-transfer fixture exercises all $16^3$ triples of simultaneous two-cell assignments twice, covering native execution and handoff histories.

## 9. Gate integration and cost

**Compilation.** Keep Nix, public options, route IDs, `routing.tablePrefixes`, policy selection and the configured-site test intact. The build-side `gate-codegen` uses the existing route graph, the locked Thompson and interpolation APIs, and one template plan per applicable action. Retain the original pattern text for diagnostics. Compile hosts independently, including the fixture site. Make the output deterministic under repeated builds. The locked regex crates serve the build and the test oracle. The daemon no longer repeats the capture search.

**Request lifetime.** A private canonical path type carries the printable-ASCII invariant from [request binding](../src/proxy/request.rs). Construct it only during canonicalization or via a checked test constructor. This avoids a second validation scan. The synchronous selector returns a miss or a host-bound route and the ordered optional spans. Resolve present spans with checked slicing of that same owned path. Keep up to two optional spans inline and allocate the exact output count once for larger answers. The register bank and scratch temporaries die before the authorization await. No capture thread list or maximum-size host bank lives in a request future.

**Action lifetime.** Preserve existing request checks, authorization and denial responses. Render the selected plan only after authorization, using the matching host descriptor and route. Preserve file decoding and validation, the existing redirect-origin and path checks, rewrite canonicalization and one append of the original query where applicable. Reserved endpoints and HTTPS enforcement retain their current order. Single pass describes **selection and extraction**. Canonicalization, rendering, validation and sending bytes have their own costs.

**Cost model.** Let $m\le n$ be the number of bytes actually consumed, $a_j$ the number of primitive operand reads and writes on edge $j$, $k$ the number of output slots and $R$ the maximum live bank size. Selector work is

```math
O\left(1+m+\sum_{j=1}^m a_j+k\right),
\qquad
\text{storage } O(R+k).
```

If a backend initializes a whole host-sized bank per call, add $O(R)$ work. A compact optional offset can use zero for missing and $i+1$ for a present position, with checked representability. At 256 registers the bank occupies 2 KiB on a 64-bit target. Temporary values for a parallel assignment can add to the frame. No allocation is needed for matching scratch. The output representation can allocate for $k>2$.

The old selector only pays the capture scan on a winning action using dollars. A tagged host may move offsets on requests that eventually miss or choose a literal. The benefit depends on this mix and on extra scans after the route alone has settled. A small row count is evidence about graph size only.

### Budget and failure policy

Preserve existing per-host limits, including 4,096 routes, 65,536 route states, 4 MiB of native source and 4,194,304 table cells. Use the following **trial** limits from issue #12 as a starting point for measurements.

| Item | Trial ceiling |
| --- | --- |
| Thompson storage | 10 MiB per expression, 64 MiB retained per host |
| Tagged control | 65,536 reachable rows, at most three times that after partition |
| Construction | 200 million charged operations, 256 MiB additional accounted payload |
| Output and bank | 256 distinct groups per action, 256 physical live offsets per row |
| Tagged table plus metadata | 32 MiB including transfers, finish plans, classes and row indices |

Register sharing and control refinement each borrow at most 20 million work units and 32 MiB from the remaining construction budget. Exhaustion discards the whole speculative result. A failed structural check stops the build. The counters account for selected payloads and work, and exclude allocator overhead and the downstream Rust compiler.

The budget design calls for charging checked sizes before allocation, including logical cells **before** compaction, tag copying, interning, bitsets, templates and analysis worklists. An all-pairs matrix can cost more than the graph. If optional register sharing exceeds its analysis budget, retain the unshared correct bank and enforce the same final limits. If a required check or representation exceeds its limit, fail with host, phase, rule if known, observed demand and limit. Recommend table hints only for native code size. Changing the backend cannot cure state explosion. No silent fallback or dropped captures.

A dense matrix at the simultaneous trial maxima would already cost $65{,}536\cdot256^2$ bytes, or 4 GiB, for a single bank at one byte per pair, even before including the constant. This exceeds the proposed construction budget. Size the analysis from actual per-row arities. Use a checked preflight estimate, demand-driven pairs where appropriate, and separate accounting for analysis of a product graph.

Run local shape, transfer, arity, projection and reduction checks on each build. Reserve the full independent products of Section 7 for bounded CI fixtures and release qualification initially. Give those checks explicit finite budgets and fail a required job on exhaustion. For an individual host, claim independently checked all-length equivalence only if its own verification completed. New limits can reject formerly valid configurations and must be measured before release.

## 10. Qualification and regression tests

The [original interpreter](https://github.com/peigongdsd/gate/issues/12) produced 212 reduced Office rows. With the new state representation the same fixture has 210 route rows, 213 raw tagged rows and 210 reduced tagged rows. Its nine transfer programs need at most three live offset registers.

The reduced machine agreed with the locked regex oracle on 966 Office paths and 143,706 synthetic cases. The all-length checker passed on those fixtures. All three generated backends agreed on the Office corpus. An independent small-machine enumeration compared a backward equation checker with forward rank normalization on 524,800 unordered pairs of 1,024 machines. Every reported difference replayed on the original machines.

A separate grammar sweep combined 12 left operands, 10 right operands, seven repetition choices and four contexts. The 3,360 patterns exercised alternation, nullable loops, search, anchors, case folding and capture aliases. On 394 inputs per pattern the selector agreed with the public regex API and the [Thompson PikeVM](https://docs.rs/regex-automata/0.4.19/regex_automata/nfa/thompson/pikevm/struct.PikeVM.html) on 1,323,840 decisions and 4,320,516 requested groups. All 918,194 successful expansions agreed with the library. These engines share implementation components. This comparison supplements the graph checks and leaves the locked library's behavior as a premise.

The additional grammar, stress and timing experiments are separate from the routine workspace tests. Their results describe the local qualification run.

### Local comparison with v0.4.0

The following measurements apply to a synthetic eight-rule host on x86-64 Linux with Rust 1.99.1, optimization level 3, thin LTO and a single code generation unit. The comparison uses the v0.4.0 selector with its ASCII check and second capture search, and the tagged selector with checked spans. Both consume the route ID and requested group lengths. Disabling every template produced byte-identical plain selector bodies on this fixture for all three backends.

Each column gives **nanoseconds per selection**, rounded to the nearest nanosecond. The benchmark alternated execution order on one CPU. It discarded a warmup and took the median of 11 batch averages, then the median over three processes. Other builds ran concurrently. These results characterize this fixture only.

| Request | v0.4.0 native | Tagged native | v0.4.0 mixed | Tagged mixed | v0.4.0 table | Tagged table |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Exact `/api/health` | 25 | 39 | 22 | 46 | 27 | 67 |
| Short miss | 29 | 17 | 15 | 17 | 24 | 32 |
| `/api/name/1234`, two groups | 183 | 52 | 175 | 62 | 181 | 105 |
| Greedy split with a 4 KiB component | 52,340 | 2,675 | 52,119 | 9,657 | 52,210 | 9,057 |
| 4 KiB miss with an unanchored rule | 7,241 | 3,118 | 2,481 | 3,054 | 8,750 | 9,224 |

A host with many short literal requests and few capture hits may therefore spend more time in selection. Keep an eye on this mix when measuring a deployment. A route that settles before the end of a long path can have a very different cost from a greedy split. Proxy throughput, queueing, TLS and upstream latency are outside this measurement.

### HTTP/2 comparison with v0.4.0

Two four-vCPU NixOS guests each ran four pairs of release builds in alternating order. Both versions used the same generated site. Each executable had the same SHA-256 digest in both guests. The client, upstream and Gate shared the guest. The workload used eight HTTP/2 connections with four streams each and 5,644,800 measured requests across 16 cases, excluding warmups. Other builds ran on the host concurrently.

Each change below is the median of eight within-pair changes. The range gives the smallest and largest observed throughput changes. CPU time comes from the Gate service cgroup. The mixed backend hands off at `/ap` within `/api`.

| Workload | Requests/s change | Observed range | CPU per request change |
| --- | ---: | ---: | ---: |
| Plain host, local 204 | +0.8% | −6.6% to +6.5% | −0.4% |
| Native, exact hit alongside captures | 0.0% | −13.3% to +6.7% | +0.3% |
| Native, 95% exact hits and 5% captured redirects | +4.9% | −3.2% to +9.5% | −4.7% |
| Native, two-field redirect | +3.3% | +0.2% to +10.0% | −5.2% |
| Native, greedy split on a 4 KiB path | +22.8% | +17.0% to +39.0% | −33.6% |
| Mixed, same split | +21.1% | +17.0% to +35.9% | −31.9% |
| Whole table, same split | +17.9% | +10.3% to +24.7% | −22.5% |
| Native, two-field upstream rewrite | +0.1% | −16.3% to +40.4% | +0.3% |

Long captured redirects improved in every pair. Literal hits, long misses and proxied requests varied in both directions. The median per-round p95 of the native split fell from 3.12 to 2.76 ms. Median Gate RSS one second after load was 23.50 MiB in v0.4.0 and 20.61 MiB with tagged selection. These short runs cannot establish long-term memory use.

In a separate instrumented selector run, zero, one and two requested groups required no heap allocations. Three groups required one allocation for the returned spans. Rendering still allocates the output string. In the default development fixture the compiler reported a 4,040-byte request filter future and a 2,616-byte dispatch future in both versions.

### Construction and physical limits

The initial reducer spent its entire work budget attempting to merge rows on both stress fixtures below. Preserving the existing route projection leaves no ambiguous rows on the repeat and only two on the mixed host. For each stress fixture the independent backward comparison established equivalence between the raw and optimized graphs on all words over the routing alphabet. Compiled probes separately exercised the generated table code.

| Host | Raw rows | Reduced rows | Charged work | Compiled probes |
| --- | ---: | ---: | ---: | ---: |
| `^/(a{1500})$` | 1,503 | 1,503 | 323,103 | 1,551 |
| 2,048 exact paths plus `^/doc/(.*)$` | 47,357 | 47,357 | 9,373,652 | 4,609 |

Before the compiler shared byte intervals these fixtures charged 733,341 and 17,999,696 work units respectively. The emitted selectors stayed byte-for-byte identical. The regression suite also checks all $94^2$ two-byte suffixes for a rule where the route is constant and overlapping classes change the winning captures.

An additional sweep varied the position of the service name in two-field patterns, the rule count (8, 32, 128 or 256) and all three backends. All 30 previously accepted selectors stayed byte-identical. The six unanchored cases with 128 or 256 rules now finished within the unchanged work budget. Their compiled selectors passed 11,526 checks. With 256 rules the optimized generator took about 2.1 seconds per backend. Compiling one standalone program containing all three versions with `rustc -O` took 303 seconds and peaked at 946 MiB. Large native matchers can still be expensive to compile.

On the larger host, a standalone optimized Rust probe with packed cells compiled in 2.67 seconds with a peak resident set of 317 MiB. The earlier tuple emitter took 45.74 seconds and 3,399 MiB on the same fixture. The binary shrank from 12,300,784 to 6,426,984 bytes. The escaped source grew from 9,416,737 to 19,197,918 bytes. The new table encodes the transitions in one byte literal, so the Rust parser builds far fewer syntax nodes. These single-run figures include compiling the probe, excluding generation of its source and the rest of Gate. The emitted syntax tree, binary size, table payload and compiler peak memory are distinct costs.

### Required examples

Each row below specifies an independent case. Compare participation and byte ranges before rendering. Exercise all applicable cases with native, all-table and mixed selectors.

| Pattern or rule | Input | Expected observation |
| --- | --- | --- |
| `^/(a)?(b*)$` | `/` | Group 1 missing, group 2 `[1,1)` |
| `^/(a*?)(a*)$` | `/aaa` | `[1,1)` and `[1,4)` |
| `^/(a*)(a*)$` | `/aaa` | `[1,4)` and `[4,4)` |
| `^/(?:a(b)?)+$` | `/aba` | Group 1 retains `[2,3)` from the first iteration |
| `(ab)` | `/zzabq` | Groups 0 and 1 both `[3,5)` |
| `$` | `/xyz` | Group 0 `[4,4)` from the final fresh start |
| `^()$` | Empty model input | Both anchors true, group 1 `[0,0)` |
| `^/(.*)$` | Raw `/é?x=1` | Canonical `/%C3%A9`, group 1 `[1,7)`, separate `?x=1` |
| Exact `/ab`, patterns `b` then `a` | `/ab` | Exact wins. Excluding it by `/a` makes `b` win. |
| Prefix `/ap` and prefix `/` | `/api` | Only the root prefix matches. |

Also include nested nullable loops, a bounded repetition, named and numeric aliases, malformed replacement braces, dollar escapes, template pieces joining into `{path}`, a winning regex with no valid group reads, a saved match that survives a failed longer alternative, repeated equal substrings at different offsets, overlapping exclusions and the crossing examples of Section 8.

### Qualification checklist

1. **Contract.** Establish the independent linear route and locked capture oracle, then template parity. Check the original fixtures and compare exact expansion, including empty versus absent replacements.
2. **Construction.** Compare the logical machine, compacted machine and independently seeded reference. Run the all-length checks. Test deterministic generation and each budget at the boundary and one unit beyond it.
3. **Negative controls.** Deliberately introduce a wrong endpoint, a lost saved match, an overwritten live start, a stale unset cell, a sequential copy cycle, a dropped or doubled crossing transfer, a wrong tie break and a route-only early return. Require a concrete counterexample or structural rejection for each fault on a fixture where it is observable.
4. **Generated code.** Compile and execute the three backends on identical sites. Interpret the emitted data independently. Compare errors, route IDs, group spans and rendered actions to the original oracle. Include the configured Nix package and the plain-host path.
5. **End to end.** Use the existing VM coverage to compare upstream request targets, redirect locations, file selection, query handling and denial behavior. A correct graph cannot by itself verify request integration.
6. **Cost.** Compare release builds with identical inputs and consumed results. Separate plain hosts, mixed misses, literal winners, short and long captures, early suffixes, greedy late splits, unanchored searches and handoffs. Record latency distributions, allocations, stack and request-future size, generated and binary bytes, compile time and peak build memory. Require unchanged plain generation and no unexplained regression. Decide the supported budgets from the measurements.
7. **Cutover.** Only after parity and cost review, switch dispatch and remove startup capture storage and the second search together. Retain the independent oracle in tests. A revert should restore the previous dispatch without changing Nix configuration.

**Implementation status.** The [compiler](../gate-codegen/src/tagged/mod.rs), [native and table emitters](../gate-codegen/src/tagged/emit.rs) and [test-only checker](../gate-codegen/src/tagged/verify.rs) now follow this construction. The independent all-length check runs on bounded fixtures. Configured hosts run structural checks and concrete comparisons. The issue body records the earlier interpreter measurements. The results in Section 10 apply to this implementation.
