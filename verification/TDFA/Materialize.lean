import TDFA.Dispatch
import TDFA.Selection
import TDFA.Tracking

namespace GateStudy.TDFA.Tracking
open Spec Spec.Path Spec.Regex Spec.Routing
open Ordered (offset endpoints)

private theorem encoded_pair {len g : Nat} {t : Tags} {s : Option Span}
    (ok : Regex.span len t g = some s) :
    (encode [s]).map offset = [t (2*g),t (2*g+1)] := by
  unfold Regex.span at ok
  cases l : t (2*g) <;> cases h : t (2*g+1) <;> rw [l,h] at ok <;> simp only at ok
  · split at ok <;> cases ok
    rfl
  · contradiction
  · contradiction
  · split at ok <;> cases ok
    rfl

private theorem encoded {len : Nat} {t : Tags} {gs : List Nat} {xs : Spans}
    (ok : Regex.project len t gs = some xs) :
    (encode xs).map offset = (endpoints gs).map t := by
  induction gs generalizing xs with
  | nil =>
    simp [Regex.project] at ok
    subst xs
    rfl
  | cons g gs ih =>
    rw [Regex.project,List.mapM_cons] at ok
    cases pair : Regex.span len t g <;> cases rest : gs.mapM (Regex.span len t) <;>
      simp [pair,rest] at ok
    rename_i s tail
    subst xs
    have join : encode (s :: tail) = encode [s] ++ encode tail := by cases s <;> rfl
    rw [join,List.map_append,encoded_pair pair,ih rest]
    simp [endpoints]

private theorem selected (slots : List Nat) (t : Tags) :
    List.ofFn (Ordered.select slots.get t) = slots.map t := by
  apply List.ext_getElem (by simp)
  intros
  simp [Ordered.select]

private theorem unique_offsets {a b : List Nat} (h : a.map offset = b.map offset) : a = b := by
  let back : Option Nat → Nat := fun v => (v.map Nat.succ).getD 0
  have inv : back ∘ offset = id := funext fun j => by cases j <;> rfl
  simpa only [List.map_map, inv, List.map_id] using congrArg (List.map back) h

/-- The Rust builder skips tracking for a route that reads no captures.
    The EOF row must have no operands in that case, or for a miss. -/
def EmptyAt (g : Machine) (id : Option Nat) :=
  ∀ q, (row g q).winner = id → (row g q).values = []

private theorem empty_run {g : Machine} {id : Option Nat} (h : EmptyAt g id)
    (q pos : Nat) (bank : Bank) (p : Bytes) (win : (TDFA.runFrom g q bank pos p).1 = id) :
    (TDFA.runFrom g q bank pos p).2 = [] := by
  induction p generalizing q pos bank with
  | nil =>
    have eq := h q win
    simp [TDFA.runFrom,finish,eq]
  | cons b bs ih =>
    rw [TDFA.runFrom] at win ⊢
    exact ih _ _ _ win

def Labelled (g : Machine) (id : Nat) (m : Matcher) : Prop :=
  match m with
  | .pattern r (j::js) => Nonempty (Tracks g id r (endpoints (j::js)).get)
  | _ => EmptyAt g (some id)

variable {n : Nat} {g : Machine} {rs : Rules n} {p : Bytes}

private theorem hit {i : Fin n} {xs : Spans}
    (valid : p.all graphic) (labels : Labelled g i.val (rs i).matcher)
    (win : (run g p).1 = some i.val) (answer : Routing.captures p (rs i) = some xs) :
    (run g p).2 = encode xs := by
  unfold Routing.captures matchRule at answer
  split at answer
  · contradiction
  have noGroups (h : EmptyAt g (some i.val)) {t : Tags}
      (eq : Regex.project p.length t [] = some xs) : (run g p).2 = encode xs := by
    simp [Regex.project] at eq
    subst xs
    exact empty_run h 0 0 _ p win
  cases matcher : (rs i).matcher <;> rw [matcher] at answer labels
  case exact key =>
    simp only [Matcher.groups] at answer
    split at answer <;> first | contradiction | exact noGroups labels (t := Ordered.empty) answer
  case prefixPath key =>
    simp only [Matcher.groups] at answer
    split at answer <;> first | contradiction | exact noGroups labels (t := Ordered.empty) answer
  case pattern r gs =>
    simp only [Matcher.groups] at answer
    cases search : Regex.search r p <;> simp [search] at answer
    rename_i t
    cases gs with
    | nil => exact noGroups labels answer
    | cons j js =>
      obtain ⟨tracker⟩ := labels
      have eq := captures tracker p valid win
      rw [search,Option.map_some,selected] at eq
      exact unique_offsets ((Option.some.inj eq).trans (encoded answer).symm)

/-- A numbered pattern must provide well-paired, in-range endpoints
    when it matches. An arbitrary instruction graph need not do so. -/
def Paired (rs : Rules n) (p : Bytes) :=
  ∀ i, eligible rs p i → (Routing.captures p (rs i)).isSome

/-- A materialized machine can be related to the specification using
    only local tracker equations, the underlying route winner, and the
    parser's capture discipline. No capture trace is supplied. -/
theorem represents (valid : p.all graphic) (paired : Paired rs p)
    (empty : EmptyAt g none) (labels : ∀ i, Labelled g i.val (rs i).matcher)
    (winner : (run g p).1 = (Routing.winner rs p).map Fin.val) :
    Represents g rs p := by
  unfold Represents Routing.select
  cases e : Routing.winner rs p with
  | none =>
    rw [e] at winner
    exact Prod.ext winner (empty_run empty 0 0 _ p winner)
  | some i =>
    rw [e] at winner
    have eligible := ((winner_iff rs p i).mp e).1
    obtain ⟨xs,answer⟩ := Option.isSome_iff_exists.mp (paired i eligible)
    simp only [answer]
    exact Prod.ext winner (hit valid (labels i) winner answer)

/-- Link the materialized graph to the already proved optimization
    comparison without assuming the full graph-level Represents predicate. -/
theorem optimized {h : Machine} {groups : Array Nat} {cert : Certificate}
    {raw : Bytes} (ok : accepts groups g h cert)
    (path : canon raw = some p) (paired : Paired rs p)
    (empty : EmptyAt g none) (labels : ∀ i, Labelled g i.val (rs i).matcher)
    (winner : (run g p).1 = (Routing.winner rs p).map Fin.val) :
    decode n p.length (run h p) = some (Routing.select rs p) := by
  rw [← normalized ok path]
  exact represented (represents (canonical_of_success path).2.2 paired empty labels winner)

end GateStudy.TDFA.Tracking
