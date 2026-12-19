import TDFA.Stack
import TDFA.Bank

namespace GateStudy.TDFA.Layout
open Ordered Spec Spec.Regex

variable {I B : Type} [DecidableEq I]

private theorem no_pending (code : I → Op I B) (none : ∀ q d, code q ≠ .consume d)
    (free seen : List I) (fallback : Option B) (todo : List (Thread I B)) :
    (Stack.run code free seen fallback todo).pending = [] := by
  induction free,seen,todo using Stack.run.induct code fallback with
  | case1 => rw [Stack.run]
  | _ =>
    rw [Stack.run]
    simp_all only [↓reduceDIte] <;> grind

/-- At EOF the builder checks only the saved bit and returns the whole
    transfer. There are no pending threads that could prefix its values. -/
theorem finish (r : Program) {w : Nat} (slots : Fin w → Nat)
    (anchored start : Bool) (f : Frontier (PC r) (Sources w))
    (saved : (Stack.execute r slots anchored start none f).saved.isSome) :
    ∃ t, (Stack.execute r slots anchored start none f).saved = some t ∧
      flatten (Stack.execute r slots anchored start none f) = List.ofFn t := by
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp saved
  refine ⟨t,h,?_⟩
  unfold flatten
  rw [h]
  unfold Stack.execute
  rw [no_pending]
  · rfl
  · intro q d
    unfold selected
    cases r.code q <;> simp <;> split <;> simp

/-- One record per live pattern. The sizes in a destination key are
    determined entirely by its control and the requested capture widths. -/
structure Block where
  width : Nat
  threads : Nat
  saved : Bool

def Block.cells (b : Block) := b.width * (b.threads + b.saved.toNat)

def block {J : Type} {w : Nat} (f : Frontier J (Sources w)) : Block :=
  ⟨w, f.pending.length, f.saved.isSome⟩

theorem size {J : Type} {w : Nat} (f : Frontier J (Sources w)) :
    (flatten f).length = (block f).cells := by
  obtain ⟨xs,o⟩ := f
  have h : (xs.flatMap (fun th => List.ofFn th.2)).length = w * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.mul_add,Nat.add_comm]
  cases o <;> simp [flatten,block,Block.cells,h,Nat.mul_add]

/-- A transition computes a frontier for every live destination pattern.
    Their program sizes and capture widths can differ. -/
structure Part where
  program : Program
  width : Nat
  result : Frontier (PC program) (Sources width)

def Part.key (p : Part) := block p.result
def Part.values (p : Part) := flatten p.result

def base (key : List Block) (i : Nat) := ((key.take i).map Block.cells).sum

private theorem count (parts : List Part) :
    (parts.flatMap Part.values).length = (parts.map Part.key |>.map Block.cells).sum := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp only [List.map_cons,List.sum_cons,Part.values,Part.key,size]

/-- The running count over a destination key agrees with the offset in
    the concatenated transfer, even for a key shared by several edges. -/
theorem locate (parts : List Part) (i : Nat) (p : Part) (atIndex : parts[i]? = some p)
    (key : List Block) (interned : key = parts.map Part.key) :
    ∃ pre post, base key i = pre.length ∧
      parts.flatMap Part.values = pre ++ p.values ++ post := by
  subst key
  refine ⟨(parts.take i).flatMap Part.values,(parts.drop (i+1)).flatMap Part.values,?_,?_⟩
  · rw [count]; simp [base]
  · have split : parts = parts.take i ++ p :: parts.drop (i+1) := by
      conv => lhs; rw [← List.take_append_drop i parts]
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp atIndex).choose]
      simp [List.getElem?_eq_some_iff.mp atIndex |>.choose_spec]
    conv => lhs; rw [split]
    simp [List.flatMap_append,List.append_assoc]

end GateStudy.TDFA.Layout
