import Tagged.MovesProof
import TDFA.Bank

open Aeneas Aeneas.Std Aeneas.Std.WP
open GateStudy.TDFA GateStudy.TDFA.Ordered GateStudy.MovesProof

namespace GateStudy.SlotsProof

abbrev Cells := alloc.vec.Vec moves.Source

private theorem fill (width offset : Usize) (room : offset.val + width.val ≤ Usize.max)
    (cells : Cells) (j : Usize) (bound : j.val ≤ width.val)
    (len : cells.val.length = j.val)
    (inv : cells.val.map decode = (List.range' offset.val j.val).map Source.old) :
    spec (moves.old_loop width offset cells j) fun out =>
      out.val.map decode = (List.range' offset.val width.val).map Source.old := by
  rw [moves.old_loop.eq_def]
  split
  · rename_i inside
    have lt : j.val < width.val := by scalar_tac
    apply spec_bind (Usize.add_spec (show offset.val + j.val ≤ Usize.max by omega))
    intro index h
    have space := width.hBounds
    apply spec_bind (alloc.vec.Vec.push_spec cells (.Old index) (by scalar_tac))
    intro more pushed
    apply spec_bind (Usize.add_spec (show j.val + (1#usize).val ≤ Usize.max by scalar_tac))
    intro next eq
    have step : next.val = j.val + 1 := by simpa using eq
    apply fill width offset room more next (by omega)
    · simp [pushed,len,step]
    · rw [step,List.range'_1_concat,pushed,List.map_append,inv]
      simp [decode,h]
  · have stop : j.val = width.val := by scalar_tac
    simp [inv,stop]
termination_by width.val - j.val
decreasing_by scalar_tac

/-- The extracted input-register builder returns exactly the symbolic
    tuple used by the implicit TDFA on every representable layout. -/
theorem old_correct (base thread width : Usize)
    (room : base.val + thread.val * width.val + width.val ≤ Usize.max) :
    spec (moves.old base thread width) fun out =>
      out.val.map decode = List.ofFn (old base.val thread.val width.val) := by
  unfold moves.old
  apply spec_bind (Usize.mul_spec (show thread.val * width.val ≤ Usize.max by omega))
  intro size mul
  apply spec_bind (Usize.add_spec (show base.val + size.val ≤ Usize.max by omega))
  intro start add
  have cap : start.val + width.val ≤ Usize.max := by omega
  apply spec_mono (fill width start cap _ 0#usize (by simp)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]))
  intro out hx
  rw [hx]
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [old,add,mul]

end GateStudy.SlotsProof

#print axioms GateStudy.SlotsProof.old_correct
