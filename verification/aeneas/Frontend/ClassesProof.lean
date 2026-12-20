import Frontend.TableProof
open Aeneas Aeneas.Std GateStudy.TableProof GateStudy.SubsetProof GateStudy.ClosureProof
namespace GateStudy.ClassesProof

def masks (g : Graph) : List U128 :=
  g.val.flatMap fun row => row.val.filterMap fun e =>
    match e.1 with
    | .Bytes m => some m
    | _ => none

theorem covered (g : Graph) (tests : List U128)
    (collect : ∀ m, m ∈ tests ↔ m ∈ masks g) : covers g tests := by
  intro row mem m dst hit
  rw [collect]
  exact List.mem_flatMap.mpr ⟨row,mem,List.mem_filterMap.mpr ⟨(_,dst),hit,rfl⟩⟩

abbrev Byte := Fin 128
def signature (tests : List U128) (bit : U128) :=
  tests.map fun m => accepts bit (.Bytes m)

theorem extracted (tests : List U128) (bit : U128) :
    key tests bit = (signature tests bit).map Result.ok := by
  simp [key,signature,Function.comp_def,closure.accepts_byte,lift,accepts]
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp

def signatures (tests : List U128) := List.ofFn fun b : Byte => signature tests (mask b)

private theorem first {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {i : Nat} {x : α}
    (read : xs[i]? = some x) : xs.idxOf x ≤ i := by
  induction xs generalizing i with
  | nil => simp at read
  | cons a xs ih =>
    cases i with
    | zero =>
      simp at read
      subst a
      simp
    | succ i =>
      have le := ih (i := i) (by simpa using read)
      rw [List.idxOf_cons]
      split <;> omega

variable (tests : List U128) (b : Byte)

theorem bound : (signatures tests).idxOf (signature tests (mask b)) ≤ b.val := by
  apply first
  rw [List.getElem?_eq_getElem (by rw [signatures,List.length_ofFn]; exact b.isLt)]
  exact congrArg some (List.getElem_ofFn (f := fun x : Byte => signature tests (mask x)) (i := b.val) (by rw [List.length_ofFn]; exact b.isLt))

/-- First insertion wins, as in entry(signature).or_insert(byte)
    over the alphabet in increasing order. -/
def rep : Byte := ⟨_,Nat.lt_of_le_of_lt (bound tests b) b.isLt⟩

theorem same : signature tests (mask (rep tests b)) = signature tests (mask b) := by
  have room : (signatures tests).idxOf (signature tests (mask b)) < (signatures tests).length := by
    rw [show (signatures tests).length = 128 by rw [signatures,List.length_ofFn]]
    exact (rep tests b).isLt
  have eq := List.getElem_idxOf room
  exact (List.getElem_ofFn (f := fun x : Byte => signature tests (mask x)) room).symm.trans eq

theorem fixed : rep tests (rep tests b) = rep tests b := by
  apply Fin.ext
  change (signatures tests).idxOf (signature tests (mask (rep tests b))) = _
  rw [same]
  rfl

#print axioms extracted
#print axioms covered
#print axioms bound
#print axioms same
#print axioms fixed
end GateStudy.ClassesProof
