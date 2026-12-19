import TDFA.Stack

namespace GateStudy.TDFA.Stack
open Ordered
variable {I B : Type} [DecidableEq I] (code : I → Op I B)

/-- Record only instructions inspected before the first accepting thread.
    Every consuming instruction counts, even if its successor was seen. -/
def inspect (free todo : List I) : List I :=
  match todo with
  | [] => []
  | q::rest =>
    if _h : q ∈ free then
      let left := free.erase q
      q :: match code q with
        | .fail | .consume _ => inspect left rest
        | .accept => []
        | .jump i _ => inspect left (i::rest)
        | .fork a b => inspect left (a::b::rest)
    else inspect free rest
termination_by 2 * free.length + todo.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    try
      have pos := List.length_pos_of_mem _h
      simp only [List.length_erase_of_mem _h]
    omega

theorem agree (other : I → Op I B) (fallback : Option B)
    (free seen : List I) (todo : List (Thread I B))
    (same : ∀ q ∈ inspect code free (todo.map Prod.fst), other q = code q) :
    run other free seen fallback todo = run code free seen fallback todo := by
  induction free,seen,todo using run.induct code fallback with
  | case1 => rw [run,run]
  | case8 free seen q t rest skip ih =>
    simp only [List.map_cons,inspect,skip,↓reduceDIte] at same
    rw [run.eq_def other,run.eq_def code]
    simpa only [skip,↓reduceDIte] using ih same
  | _ =>
    simp only [List.map_cons] at same
    rw [inspect] at same
    simp_all only [↓reduceDIte,List.forall_mem_cons]
    rw [run.eq_def other,run.eq_def code]
    simp_all only [↓reduceDIte,↓reduceIte,List.map_cons] <;>
      (rename_i ih; first | exact ih same.2 | (have h := ih same.2; grind))

open Spec Spec.Regex
variable (r : Program) {w : Nat} (slots : Fin w → Nat)
  (anchored start : Bool) (f : Frontier (PC r) (Sources w))

def visited (b : UInt8) :=
  let stack := if !f.saved.isSome && (start || !anchored) then
      f.pending.map Prod.fst ++ [r.entry]
    else f.pending.map Prod.fst
  inspect (selected r slots Source.boundary start (some b)) (List.finRange r.size) stack

/-- Byte equality is required only for tests actually visited by the
    first execution. No assumption about the second trace is needed. -/
theorem reuse (a b : UInt8)
    (same : ∀ q ∈ visited r slots anchored start f a, ∀ lo hi next,
      r.code q = .byte lo hi next →
      ((lo ≤ a ∧ a ≤ hi) ↔ (lo ≤ b ∧ b ≤ hi))) :
    execute r slots anchored start (some b) f = execute r slots anchored start (some a) f := by
  unfold execute
  apply agree
  intro q mem
  have here : q ∈ visited r slots anchored start f a := by
    unfold visited
    split at mem <;> (rename_i branch; simpa only [branch,Bool.false_eq_true,↓reduceIte,List.map_append,List.map_cons,List.map_nil] using mem)
  unfold selected
  cases h : r.code q <;> try rfl
  simp only [same q here _ _ _ h]

end GateStudy.TDFA.Stack
