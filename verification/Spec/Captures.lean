import Spec.Path

/- Ordered search on the anchored Thompson program for one pattern.
   A parser supplies numbered instructions and group metadata. The byte
   alphabet has no line terminators, so all supported anchors reduce to
   the two boundary tests. No capture can affect future control flow. -/
namespace GateStudy.Spec
open Path

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

abbrev Spans := List (Option Span)

namespace Regex
inductive Inst (n : Nat) where
  | fail
  | accept
  | fork (first second : Fin n)
  | beginPath (next : Fin n)
  | endPath (next : Fin n)
  | save (slot : Nat) (next : Fin n)
  | byte (lo hi : UInt8) (next : Fin n)

structure Program where
  size : Nat
  entry : Fin size
  code : Fin size → Inst size

-- Numbered slot pairs are (2*g, 2*g+1) after group metadata resolution.
abbrev Tags := Nat → Option Nat

/-- Follow the preferred alternative first. Revisiting a PC at the same
    boundary along one branch cannot improve that branch. Consuming a byte
    resets the set. This deliberately simple reference may backtrack. -/
private def visit (r : Program) (pc : Fin r.size) (pos : Nat)
    (input : Bytes) (remaining : List (Fin r.size)) (tags : Tags)
    (fuel : Nat) (bound : input.length * r.size + remaining.length ≤ fuel) : Option Tags :=
  if h : pc ∈ remaining then
    -- At most one visit per PC per boundary on a branch. This bound
    -- follows from the input, so exhaustion cannot discard a match.
    have posLen := List.length_pos_of_mem h
    match fuel with
    | 0 => False.elim (by omega)
    | k + 1 =>
      let rest := remaining.erase pc
      have smaller : input.length * r.size + rest.length ≤ k := by
        simp only [rest, List.length_erase_of_mem h]
        omega
      let step := fun next bank => visit r next pos input rest bank k smaller
      match r.code pc with
      | .fail => none
      | .accept => some tags
      | .fork a b => step a tags <|> step b tags
      | .beginPath next => if pos = 0 then step next tags else none
      | .endPath next => if input.isEmpty then step next tags else none
      | .save slot next => step next (fun i => if i = slot then some pos else tags i)
      | .byte lo hi next =>
        match input with
        | b :: tail =>
          if lo ≤ b ∧ b ≤ hi then
            visit r next (pos + 1) tail (List.finRange r.size) tags k (by
              simp only [List.length_cons, Nat.succ_mul] at bound
              rw [List.length_finRange]
              omega)
          else none
        | [] => none
  else none
termination_by structural fuel

/-- Include the EOF start for an empty match. Each attempt has fresh tags. -/
def search (r : Program) (p : Bytes) : Option Tags :=
  (List.range (p.length + 1)).findSome? fun start =>
    let suffix := p.drop start
    visit r r.entry start suffix (List.finRange r.size) (fun _ => none)
      (suffix.length * r.size + r.size) (by simp)

-- The outer option rejects damaged endpoint pairs. The inner one is
-- nonparticipation, distinct from a participating empty interval [i,i).
def span (n : Nat) (tags : Tags) (g : Nat) : Option (Option Span) :=
  match tags (2*g), tags (2*g+1) with
  | none, none => if g = 0 then none else some none
  | some l, some h => if l ≤ h ∧ h ≤ n then some (some ⟨l,h⟩) else none
  | _, _ => none

def project (n : Nat) (tags : Tags) (groups : List Nat) : Option Spans :=
  groups.mapM (span n tags)

def Valid (n g : Nat) : Option Span → Prop
  | none => g ≠ 0
  | some s => s.lo ≤ s.hi ∧ s.hi ≤ n

theorem span_valid {n g : Nat} {t : Tags} {s : Option Span} (h : span n t g = some s) :
    Valid n g s := by
  unfold span at h
  split at h
  · split at h <;> cases h
    assumption
  · split at h <;> cases h
    assumption
  · contradiction

theorem projection_valid {n : Nat} {t : Tags} {groups : List Nat} {xs : Spans}
    (h : project n t groups = some xs) :
    groups.length = xs.length ∧ ∀ pair ∈ groups.zip xs, Valid n pair.1 pair.2 := by
  induction groups generalizing xs with
  | nil =>
    cases h
    simp
  | cons g gs ih =>
    simp only [project, List.mapM_cons, Option.bind_eq_bind] at h
    cases one : span n t g <;> cases rest : project n t gs <;>
      simp [one, show gs.mapM (span n t) = _ from rest] at h
    cases h
    have tail := ih rest
    simp [tail.1, span_valid one]
    exact fun a b => tail.2 (a,b)

end Regex
end GateStudy.Spec
