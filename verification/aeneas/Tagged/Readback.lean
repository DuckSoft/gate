import Tagged.CellsProof
import Loops

open Aeneas Aeneas.Std GateStudy.Loops
namespace GateStudy.Readback

abbrev Lookup (C : Type) := core.ops.function.Fn C Usize (Usize × Usize)
variable {R E : Type} (reader : Lookup R) (edge : Lookup E)
    (base width : Usize) (classes : Slice U8) (read : R) (expected : E)

private theorem asserted {p : Prop} [Decidable p] {x : Unit} (h : massert p = .ok x) : p := by
  by_cases hp : p
  · exact hp
  · simp [massert,hp] at h

theorem column (i : Usize) (xs : List U8) (tail : classes.val.drop i.val = xs)
    (run : cells.verify_loop reader edge base width classes read expected i = .ok ()) :
    ∀ j (hj : j < xs.length),
      ∃ b index dest op : Usize, b.val = i.val + j ∧
        xs[j].val < width.val ∧ index.val = base.val + xs[j].val ∧
        reader.call read index = .ok (dest,op) ∧ edge.call expected b = .ok (dest,op) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [cells.verify_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,lift] at run
    obtain ⟨_,valid,run⟩ := bind_inv run
    obtain ⟨index,add,run⟩ := bind_inv run
    obtain ⟨⟨dst,op⟩,data,run⟩ := bind_inv run
    obtain ⟨⟨target,cmd⟩,want,run⟩ := bind_inv run
    obtain ⟨_,targetEq,run⟩ := bind_inv run
    obtain ⟨_,cmdEq,run⟩ := bind_inv run
    simp only [inc,bind_ok] at run
    intro j hj
    cases j with
    | zero =>
      have cast : (UScalar.cast .Usize x).val = x.val := by
        rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
        simp [UScalarTy.numBits]
      have below := asserted valid
      have pos := add_inv add
      rw [cast] at pos
      refine ⟨i,index,dst,op,rfl,?_,pos,data,?_⟩
      · simpa [cast] using below
      · rw [asserted targetEq,asserted cmdEq,want]
    | succ j =>
      obtain ⟨b,c,d,o,idx,h⟩ := ih k rest run j (Nat.lt_of_succ_lt_succ hj)
      rw [next_inv inc] at idx
      exact ⟨b,c,d,o,by omega,h⟩

theorem row (finish : Usize)
    (run : cells.verify reader edge base width classes finish read expected = .ok ()) :
    (∃ index : Usize, index.val = base.val + width.val ∧
      reader.call read index = .ok (finish,0#usize)) ∧
    ∀ j (hj : j < classes.val.length),
      ∃ b index dest op : Usize, b.val = j ∧
        classes.val[j].val < width.val ∧ index.val = base.val + classes.val[j].val ∧
        reader.call read index = .ok (dest,op) ∧ edge.call expected b = .ok (dest,op) := by
  unfold cells.verify at run
  obtain ⟨index,add,run⟩ := bind_inv run
  obtain ⟨⟨dst,op⟩,hit,run⟩ := bind_inv run
  obtain ⟨_,last,run⟩ := bind_inv run
  obtain ⟨_,empty,run⟩ := bind_inv run
  rw [asserted last,asserted empty] at hit
  refine ⟨⟨index,add_inv add,hit⟩,?_⟩
  simpa only [show (0#usize).val = 0 from rfl,Nat.zero_add] using
    column reader edge base width classes read expected 0#usize _ (by simp) run

end GateStudy.Readback
#print axioms GateStudy.Readback.column
#print axioms GateStudy.Readback.row
