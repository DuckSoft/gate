import Spec.Captures

namespace GateStudy.Spec.Routing
open Path

inductive Matcher where
  | exact (key : String)
  | pattern (program : Regex.Program) (requested : List Nat)
  | prefixPath (key : String)

structure Rule where
  matcher : Matcher
  exclude : List String := []

def segment (key p : Bytes) : Bool :=
  key.isPrefixOf p &&
    (key.length == p.length || key.getLast? == some 47 || p[key.length]? == some 47)

def Matcher.groups : Matcher → List Nat
  | .pattern _ requested => requested
  | _ => []

/-- Exclusions are byte prefixes, unlike literal location prefixes. -/
def matchRule (p : Bytes) (r : Rule) : Option Regex.Tags :=
  if r.exclude.any (fun e => (literal e).isPrefixOf p) then none
  else
    let empty : Regex.Tags := fun _ => none
    match r.matcher with
    | .exact k => if literal k = p then some empty else none
    | .prefixPath k => if segment (literal k) p then some empty else none
    | .pattern prog _ => Regex.search prog p

-- On eligible prefixes the length cannot exceed the length of the path.
def priority (p : Bytes) : Matcher → Nat
  | .exact _ => 0
  | .pattern .. => 1
  | .prefixPath key => 2 + (p.length - (literal key).length)

variable {n : Nat}
abbrev Rules (n : Nat) := Fin n → Rule

/-- Encode the lexicographic pair (priority, original index) in base n. -/
def rank (rs : Rules n) (p : Bytes) (i : Fin n) : Nat :=
  n * priority p (rs i).matcher + i.val

theorem rank_lt (rs : Rules n) (p : Bytes) {i j : Fin n}
    (better : priority p (rs i).matcher < priority p (rs j).matcher) :
    rank rs p i < rank rs p j := by
  have h := Nat.mul_le_mul_left n better
  rw [Nat.mul_succ] at h
  unfold rank
  omega

theorem rank_injective (rs : Rules n) (p : Bytes) {i j : Fin n}
    (h : rank rs p i = rank rs p j) : i = j := by
  have eq := congrArg (· % n) h
  simp only [rank, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at eq
  exact Fin.ext eq

def eligible (rs : Rules n) (p : Bytes) (i : Fin n) : Bool := (matchRule p (rs i)).isSome

def Winner (rs : Rules n) (p : Bytes) (i : Fin n) : Prop :=
  eligible rs p i ∧ ∀ j, eligible rs p j → rank rs p i ≤ rank rs p j

def winner (rs : Rules n) (p : Bytes) : Option (Fin n) :=
  ((List.finRange n).filter (eligible rs p)).minOn? (rank rs p)

theorem unique (rs : Rules n) (p : Bytes) {i j : Fin n}
    (hi : Winner rs p i) (hj : Winner rs p j) : i = j :=
  rank_injective rs p (Nat.le_antisymm (hi.2 j hj.1) (hj.2 i hi.1))

theorem miss_iff (rs : Rules n) (p : Bytes) :
    winner rs p = none ↔ ∀ i, eligible rs p i = false := by
  simp [winner, List.minOn?_eq_ite, List.filter_eq_nil_iff, List.mem_finRange]

theorem winner_iff (rs : Rules n) (p : Bytes) (i : Fin n) :
    winner rs p = some i ↔ Winner rs p i := by
  have sound : ∀ j, winner rs p = some j → Winner rs p j := by
    intro j h
    have mem := List.minOn?_mem h
    refine ⟨(List.mem_filter.mp mem).2, ?_⟩
    intro k ek
    unfold winner at h
    rw [List.minOn?_eq_ite] at h
    split at h <;> cases h
    exact List.apply_minOn_le_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _, ek⟩)
  refine ⟨sound i, fun hi => ?_⟩
  cases h : winner rs p with
  | none => exact absurd hi.1 (by simp [(miss_iff rs p).mp h i])
  | some j => rw [unique rs p (sound j h) hi]

def captures (p : Bytes) (r : Rule) : Option Spans := do
  let t ← matchRule p r
  Regex.project p.length t r.matcher.groups

inductive Selection (n : Nat) where
  | miss
  | invalid (i : Fin n)
  | hit (i : Fin n) (spans : Spans)
  deriving DecidableEq, Repr

/-- Project only after selection. An invalid projection is terminal. -/
def select (rs : Rules n) (p : Bytes) : Selection n :=
  match winner rs p with
  | none => .miss
  | some i => match captures p (rs i) with
    | none => .invalid i
    | some xs => .hit i xs

theorem hit_iff (rs : Rules n) (p : Bytes) (i : Fin n) (xs : Spans) :
    select rs p = .hit i xs ↔ Winner rs p i ∧ captures p (rs i) = some xs := by
  rw [← winner_iff]
  unfold select
  cases winner rs p with
  | none => simp
  | some j =>
    cases e : captures p (rs j) <;> simp <;> grind

theorem hit_valid {rs : Rules n} {p : Bytes} {i : Fin n} {xs : Spans}
    (h : select rs p = .hit i xs) :
    (rs i).matcher.groups.length = xs.length ∧
    ∀ pair ∈ (rs i).matcher.groups.zip xs, Regex.Valid p.length pair.1 pair.2 := by
  have proj := ((hit_iff rs p i xs).mp h).2
  unfold captures at proj
  cases e : matchRule p (rs i) <;> rw [e] at proj
  case none => contradiction
  case some => exact Regex.projection_valid proj

end GateStudy.Spec.Routing
