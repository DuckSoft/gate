import Pruning
import Frontend.PriorityProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.PriorityProof
open GateStudy.Spec GateStudy.Spec.Routing

namespace GateStudy.PruningProof

/-- An accepting, unexcluded rule with no remaining exclusion search. -/
def settled (r : pruning.Activity) := r.accepted = true ∧ r.excluded = false ∧ r.pending = false

private theorem scan (s : Slice pruning.Activity) (i : Usize) (xs : List pruning.Activity)
    (tail : s.val.drop i.val = xs) :
    ∃ cut, pruning.dominator_loop s i = .ok cut ∧
      ∀ j, cut = some j → ∃ r, s.val[j.val]? = some r ∧ settled r := by
  induction xs generalizing i with
  | nil =>
    have stop : ¬ i < s.len := by simpa using tail
    rw [pruning.dominator_loop.eq_def]
    exact ⟨none, by simp [stop], by simp⟩
  | cons x xs ih =>
    obtain ⟨lt,at_i,j,add,rest⟩ := slice_step tail
    obtain ⟨cut,ok,valid⟩ := ih j rest
    rw [pruning.dominator_loop.eq_def]
    simp only [ite_eq_left lt, at_i, bind_ok, add, ok]
    by_cases hit : settled x
    · refine ⟨some i, by simp [hit.1, hit.2.1, hit.2.2], ?_⟩
      intro k e
      cases e
      exact ⟨x,read_inv at_i,hit⟩
    · refine ⟨cut,?_,valid⟩
      cases a : x.accepted <;> cases b : x.excluded <;> cases c : x.pending <;>
        simp_all only [settled, Bool.false_eq_true, not_true_eq_false, Bool.true_eq_false,
          true_and, false_and, ↓reduceIte]

/-- The proof only needs soundness. Any settled rule supplies a safe cut. -/
theorem dominator_correct (s : Slice pruning.Activity) :
    ∃ cut, pruning.dominator s = .ok cut ∧
      ∀ j, cut = some j → ∃ r, s.val[j.val]? = some r ∧ settled r :=
  scan s _ _ rfl

/-- Work on epsilon-closed sets. A step is one byte followed by closure,
    or the final EOF closure. Shared nodes include root 0 and the trie. -/
structure View (N : Type) where
  owner : N → Option Usize
  accept : N → Prop
  marker : N → Prop
  pending : N → Prop

variable {N : Type} (v : View N)

abbrev Nodes (N : Type) := N → Prop

def has (x : Nodes N) (i : Usize) (f : N → Prop) :=
  ∃ q, x q ∧ v.owner q = some i ∧ f q

def blocked (x : Nodes N) (i : Usize) := has v x i v.marker

def wins (x : Nodes N) (i : Usize) := has v x i v.accept ∧ ¬blocked v x i

def permanent (x : Nodes N) (i : Usize) := wins v x i ∧ ¬has v x i v.pending

def live (x : Nodes N) (i : Usize) := ∀ j : Usize, j.val < i.val → ¬permanent v x j

def same (x y : Nodes N) (o : Option Usize) :=
  ∀ q, v.owner q = o → (x q ↔ y q)

structure Related (x y : Nodes N) : Prop where
  shared : same v x y none
  owner : ∀ i, live v x i → (blocked v x i ∧ blocked v y i) ∨ same v x y (some i)

variable {v} {x y z : Nodes N} {i : Usize}

private theorem observed (eq : same v x y (some i)) (f : N → Prop) :
    has v x i f ↔ has v y i f := by
  unfold has
  exact exists_congr fun q => by
    by_cases e : v.owner q = some i
    · rw [eq q e]
    · simp [e]

theorem decision (rel : Related v x y) (active : live v x i) :
    wins v x i ↔ wins v y i := by
  rcases rel.owner i active with ⟨a,b⟩ | eq
  · simp [wins,a,b]
  · unfold wins blocked
    rw [observed eq v.accept, observed eq v.marker]

private theorem still_live (rel : Related v x y) (li : live v x i) : live v y i := by
  intro j lt hj
  have lj : live v x j := fun k kl => li k (by omega)
  rcases rel.owner j lj with ⟨_,b⟩ | eq
  · exact hj.1.2 b
  · exact li j lt ⟨(decision rel lj).mpr hj.1, fun h => hj.2 ((observed eq _).mp h)⟩

/-- Record only the input adapter for the boolean flags. The pruning
    threshold and the keep decision come from extracted Rust. -/
structure Summary (v : View N) (x : Nodes N) (s : Slice pruning.Activity) : Prop where
  covers : ∀ q j, v.owner q = some j → ∃ row, s.val[j.val]? = some row
  fields : ∀ i : Usize, ∀ r, s.val[i.val]? = some r →
    (r.accepted = true ↔ has v x i v.accept) ∧
    (r.excluded = true ↔ blocked v x i) ∧
    (r.pending = true ↔ has v x i v.pending)

def prune (v : View N) (x : Nodes N) (s : Slice pruning.Activity) (cut : Option Usize) : Nodes N := by
  classical
  exact fun q => x q ∧ match v.owner q with
    | none => True
    | some k => ∃ row, s.val[k.val]? = some row ∧
        pruning.keep cut k row.excluded (row.excluded && decide (v.marker q)) = .ok true

theorem prune_correct (rel : Related v x y)
    {s : Slice pruning.Activity} (snapshot : Summary v y s) :
    ∃ cut, pruning.dominator s = .ok cut ∧ Related v x (prune v y s cut) := by
  classical
  obtain ⟨cut,ok,sound⟩ := dominator_correct s
  refine ⟨cut,ok,?_,?_⟩
  · intro q own
    simp [prune, own, rel.shared q own]
  intro j active
  have keep_rank : ∀ k, cut = some k → ¬j > k := by
    intro k e gt
    obtain ⟨r,at_k,a,b,c⟩ := sound k e
    obtain ⟨aa,bb,cc⟩ := snapshot.fields k r at_k
    exact still_live rel active k (by scalar_tac)
      ⟨⟨aa.mp a, fun h => by simp [b] at bb; exact bb h⟩, fun h => by simp [c] at cc; exact cc h⟩
  have keep (q : N) (own : v.owner q = some j) :
      prune v y s cut q ↔ y q ∧ (¬blocked v y j ∨ v.marker q) := by
    obtain ⟨row,at_j⟩ := snapshot.covers q j own
    have bit := (snapshot.fields j row at_j).2.1
    simp only [prune, own, at_j, Option.some.injEq, exists_eq_left']
    rw [← bit]
    cases e : cut with
    | none => cases row.excluded <;> simp [pruning.keep]
    | some k =>
      have h := keep_rank k e
      cases row.excluded <;> simp [pruning.keep,h]
  by_cases b : blocked v y j
  · left
    have before : blocked v x j := by
      rcases rel.owner j active with ⟨a,_⟩ | eq
      · exact a
      · exact (observed eq _).mpr b
    obtain ⟨q,hq,own,mark⟩ := b
    exact ⟨before,q,(keep q own).mpr ⟨hq,.inr mark⟩,own,mark⟩
  · right
    rcases rel.owner j active with ⟨_,bad⟩ | eq
    · contradiction
    intro q own
    simp [keep q own, eq q own,b]

/-- A closed step cannot pass between rule owners. An acceptance and an
    exclusion marker each persist. Anchored exclusions can only advance
    from the same rule's still-pending nodes or an existing marker. -/
structure Closed (v : View N) (r : N → N → Prop) : Prop where
  isolated : ∀ q t, r q t → v.owner q = none ∨ v.owner q = v.owner t
  accept : ∀ q, v.accept q → r q q
  marker : ∀ q, v.marker q → r q q
  anchored : ∀ q t, r q t → (v.marker t ∨ v.pending t) →
    v.owner q = v.owner t ∧ (v.marker q ∨ v.pending q)

def image (r : N → N → Prop) (x : Nodes N) : Nodes N := fun t => ∃ q, x q ∧ r q t

variable {r : N → N → Prop}

private theorem persists (step : Closed v r) (b : blocked v x i) :
    blocked v (image r x) i := by
  obtain ⟨q,there,own,mark⟩ := b
  exact ⟨q,⟨q,there,step.marker q mark⟩,own,mark⟩

private theorem stable (step : Closed v r) (w : permanent v x i) :
    permanent v (image r x) i := by
  obtain ⟨⟨⟨q,there,own,mark⟩,allowed⟩,done⟩ := w
  have no (t : N) (mem : image r x t) (tag : v.owner t = some i)
      (excl : v.marker t ∨ v.pending t) : False := by
    obtain ⟨u,hu,edge⟩ := mem
    obtain ⟨e,bad⟩ := step.anchored u t edge excl
    rcases bad with m | pending
    · exact allowed ⟨u,hu,e.trans tag,m⟩
    · exact done ⟨u,hu,e.trans tag,pending⟩
  refine ⟨⟨⟨q,⟨q,there,step.accept q mark⟩,own,mark⟩,?_⟩,?_⟩
  · rintro ⟨t,mem,tag,b⟩
    exact no t mem tag (.inl b)
  · rintro ⟨t,mem,tag,p⟩
    exact no t mem tag (.inr p)

private theorem agree_image (isolated : ∀ q t, r q t → v.owner q = none ∨ v.owner q = v.owner t) (shared : same v x y none)
    {o : Option Usize} (owned : same v x y o) : same v (image r x) (image r y) o := by
  intro t tag
  apply exists_congr
  intro q
  by_cases e : r q t
  · rcases isolated q t e with free | eq
    · rw [shared q free]
    · rw [owned q (eq.trans tag)]
  · simp [e]

theorem advance (rel : Related v x y) (step : Closed v r) :
    Related v (image r x) (image r y) := by
  refine ⟨agree_image step.isolated rel.shared rel.shared, ?_⟩
  intro j active
  have before : live v x j := fun k lt h => active k lt (stable step h)
  rcases rel.owner j before with ⟨a,b⟩ | eq
  · exact .inl ⟨persists step a,persists step b⟩
  · exact .inr (agree_image step.isolated rel.shared eq)

/-- The unpruned and pruned sets after the initial closure and any
    number of closed byte steps. Each new set is pruned by Rust. -/
inductive Reachable (v : View N) : Nodes N → Nodes N → Prop where
  | initial (s : Slice pruning.Activity) (start : Nodes N) (cut : Option Usize)
      (flags : Summary v start s) (picked : pruning.dominator s = .ok cut) :
      Reachable v start (prune v start s cut)
  | next {a b : Nodes N} (prior : Reachable v a b) (r : N → N → Prop)
      (step : Closed v r) (s : Slice pruning.Activity) (cut : Option Usize)
      (flags : Summary v (image r b) s) (picked : pruning.dominator s = .ok cut) :
      Reachable v (image r a) (prune v (image r b) s cut)

theorem invariant (path : Reachable v x y) : Related v x y := by
  induction path with
  | initial s start cut flags picked =>
    have refl : Related v start start := ⟨fun _ _ => Iff.rfl,fun _ _ => .inr (fun _ _ => Iff.rfl)⟩
    obtain ⟨_,e,rel⟩ := prune_correct refl flags
    rw [picked] at e
    simp at e
    cases e
    exact rel
  | next _ _ step _ _ flags picked ih =>
    obtain ⟨_,e,rel⟩ := prune_correct (advance ih step) flags
    rw [picked] at e
    simp at e
    cases e
    exact rel

/-- EOF closure may enable end assertions. Exclusion markers persist.
    A rule that was already permanent cannot be excluded at EOF. -/
structure End (v : View N) (x : Nodes N) (r : N → N → Prop) : Prop where
  isolated : ∀ q t, r q t → v.owner q = none ∨ v.owner q = v.owner t
  marker : ∀ q, v.marker q → r q q
  accept : ∀ q, v.accept q → r q q
  no_end_assertion : ∀ j, blocked v (image r x) j → blocked v x j

private theorem eof (rel : Related v x y) (finish : End v x r)
    (first : ∀ j : Usize, j.val < i.val → ¬wins v (image r x) j) :
    wins v (image r x) i ↔ wins v (image r y) i := by
  have before : live v x i := by
    intro j lt w
    obtain ⟨q,there,own,mark⟩ := w.1.1
    exact first j lt ⟨⟨q,⟨q,there,finish.accept q mark⟩,own,mark⟩,
      fun b => w.1.2 (finish.no_end_assertion j b)⟩
  rcases rel.owner i before with ⟨a,b⟩ | eq
  · have stuck {u : Nodes N} (blocked' : blocked v u i) : ¬wins v (image r u) i := by
      obtain ⟨q,hq,own,mark⟩ := blocked'
      exact fun h => h.2 ⟨q,⟨q,hq,finish.marker q mark⟩,own,mark⟩
    simp [stuck a,stuck b]
  · have after := agree_image finish.isolated rel.shared eq
    unfold wins blocked
    rw [observed after v.accept, observed after v.marker]

variable {n : Nat} (rs : Rules n) (p : Path.Bytes) (m : Marks)
  (row : Fin n → priority.Predicate) (slot : Fin n → Usize)

/-- The unpruned recognizer supplies language membership. The actual
    search reads the pruned marks. Only indices before the first match
    have to stay in correspondence. -/
private theorem frontier (path : Reachable v x y) (finish : End v x r)
    (raw : ∀ k, eligible rs p k ↔ wins v (image r x) (slot k))
    (read : ∀ k, visible m (row k) ↔ wins v (image r y) (slot k))
    (ids : List (Fin n)) (offset : Nat)
    (indices : ids.map (fun k => (slot k).val) = List.range' offset ids.length)
    (before : ∀ j : Usize, j.val < offset → ¬wins v (image r x) j) :
    Frontier m rs p row ids := by
  induction ids generalizing offset with
  | nil => trivial
  | cons k ks ih =>
    simp only [List.length_cons,List.range'_succ,List.map_cons,List.cons.injEq] at indices
    constructor
    · apply Bool.eq_iff_iff.mpr
      rw [read,raw]
      exact (eof (invariant path) finish (fun j lt => before j (by omega))).symm
    intro miss
    apply ih (offset + 1) indices.2
    intro j lt
    by_cases older : j.val < offset
    · exact before j older
    · have eq : j = slot k := UScalar.eq_of_val_eq (by omega)
      rw [eq, ← raw, miss]
      simp

/-- Every prefix, regardless of its length or number of previous cuts.
    No relation between the initial and final *answers* is assumed. -/
theorem pruned_winner (path : Reachable v x y) (finish : End v x r)
    (raw : ∀ k, eligible rs p k ↔ wins v (image r x) (slot k))
    (read : ∀ k, visible m (row k) ↔ wins v (image r y) (slot k))
    (s : Slice priority.Predicate) (ids : List (Fin n))
    (layout : s.val = ids.map row) (original : ∀ i, (row i).id.val = i.val)
    (ordered : ids.Pairwise (earlier rs)) (covers : ∀ i, i ∈ ids)
    (indices : ids.map (fun k => (slot k).val) = List.range' 0 ids.length) :
    ∃ out, priority.winner member s m = .ok out ∧
      out.map (fun id => id.val) = (Routing.winner rs p).map Fin.val :=
  winner_correct m rs p row s ids layout original ordered covers
    (frontier rs p m row slot path finish raw read ids 0 indices (by simp))

end GateStudy.PruningProof

#print axioms GateStudy.PruningProof.dominator_correct
#print axioms GateStudy.PruningProof.invariant
#print axioms GateStudy.PruningProof.pruned_winner
