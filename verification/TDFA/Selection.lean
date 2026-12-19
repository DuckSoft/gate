import TDFA.Bank
import Spec.Routing

namespace GateStudy.TDFA.Ordered
open Spec Spec.Path Spec.Regex Spec.Routing

/-- Store only the two endpoints of each requested group. -/
def endpoints (groups : List Nat) : List Nat := groups.flatMap fun i => [2*i,2*i+1]

def expand (slots : List Nat) (values : Cells slots.length (Option Nat)) : Tags :=
  fun j => if h : slots.idxOf j < slots.length then values ⟨_,h⟩ else none

private theorem lookup (slots : List Nat) (t : Tags) {j : Nat} (mem : j ∈ slots) :
    expand slots (select slots.get t) j = t j := by
  simp [expand, select, List.idxOf_lt_length_of_mem mem, List.getElem_idxOf]

private theorem project (len : Nat) (slots : List Nat) (t : Tags) (groups : List Nat)
    (kept : endpoints groups ⊆ slots) :
    Regex.project len (expand slots (select slots.get t)) groups = Regex.project len t groups := by
  unfold Regex.project
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    have lo : 2*g ∈ slots := kept (by simp [endpoints])
    have hi : 2*g+1 ∈ slots := kept (by simp [endpoints])
    have rest : endpoints gs ⊆ slots := fun _ h => kept (by simpa [endpoints] using
      (List.mem_append_right [2*g,2*g+1] h))
    have span : Regex.span len (expand slots (select slots.get t)) g = Regex.span len t g := by
      unfold Regex.span
      rw [lookup slots t lo,lookup slots t hi]
    rw [List.mapM_cons,List.mapM_cons,span,ih rest]

/-- After selecting a winner, only its projection is observable.
    An unrequested group cannot affect success, failure or any returned span. -/
def invoke (bank : Bank) (p : Bytes) : Matcher → Option Spans
  | .pattern r groups => do
    let slots := endpoints groups
    let t ← runFrom r slots.get 0 ⟨[],false⟩ bank p
    Regex.project p.length (expand slots t) groups
  | _ => some []

theorem invoke_correct (bank : Bank) (p : Bytes) (r : Rule)
    (hit : (matchRule p r).isSome) :
    invoke bank p r.matcher = Routing.captures p r := by
  unfold Routing.captures
  unfold matchRule at hit ⊢
  split at hit
  · contradiction
  rename_i permitted
  simp only [permitted]
  cases h : r.matcher with
  | exact key =>
    rw [h] at hit
    split at hit <;> first | contradiction | simp_all [invoke,Matcher.groups,Regex.project]
  | prefixPath key =>
    rw [h] at hit
    split at hit <;> first | contradiction | simp_all [invoke,Matcher.groups,Regex.project]
  | pattern prog groups =>
    simp only [invoke, Matcher.groups, compile_correct]
    cases Regex.search prog p with
    | none => rfl
    | some t => exact project _ _ t groups (List.Subset.refl _)

variable {n : Nat}

def decideWinner (rs : Rules n) (bank : Bank) (p : Bytes) :
    Option Nat → Option (Selection n)
  | none => some .miss
  | some i => if valid : i < n then
      let j := (⟨i,valid⟩ : Fin n)
      some (match invoke bank p (rs j).matcher with
        | none => .invalid j
        | some xs => .hit j xs)
    else none

theorem decide_correct (rs : Rules n) (bank : Bank) (p : Bytes) (out : Option Nat)
    (winner : out = (Routing.winner rs p).map Fin.val) :
    decideWinner rs bank p out = some (Routing.select rs p) := by
  rw [winner,Routing.select]
  cases win : Routing.winner rs p with
  | none => rfl
  | some i =>
    have hit := ((winner_iff rs p i).mp win).1
    simp only [Option.map_some, decideWinner, i.isLt, ↓reduceDIte, Fin.eta,
      invoke_correct bank p (rs i) hit]
    cases Routing.captures p (rs i) <;> rfl

end GateStudy.TDFA.Ordered
