import Ranges
import Loops

open Aeneas Aeneas.Std GateStudy.Loops

namespace GateStudy.RangeProof

/-- Interpret each pattern as its inclusive list of byte keys. -/
def interval (a b : Usize) := List.range' a.val (b.val + 1 - a.val)

def writer : core.ops.function.FnMut (List Nat) (Usize × Usize) Unit where
  FnOnceInst := ⟨fun _ _ => .ok ()⟩
  call_mut out pair := .ok ((), out ++ interval pair.1 pair.2)

private theorem one (i : Usize) : interval i i = [i.val] := by
  simp [interval, List.range'_succ]

private theorem extend {a b c : Usize} (ordered : a.val ≤ b.val) (eq : c.val = b.val + 1) :
    interval a c = interval a b ++ [c.val] := by
  unfold interval
  rw [show c.val + 1 - a.val = (b.val + 1 - a.val) + 1 from by omega, List.range'_concat]
  simp [show a.val + (b.val + 1 - a.val) = c.val from by omega]

private theorem succ (b : Usize) (space : b.val < Usize.max) :
    ∃ c : Usize, (b + 1#usize : Result Usize) = .ok c ∧ c.val = b.val + 1 := by
  change ∃ c, UScalar.add b 1#usize = Result.ok c ∧ _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  split <;> simp_all [Usize.max, Usize.numBits]; omega

private theorem loop (s : Slice Usize) (out : List Nat) (a b i : Usize)
    (xs : List Usize) (tail : s.val.drop i.val = xs)
    (ordered : a.val ≤ b.val) (room : b.val < Usize.max)
    (bounded : ∀ x ∈ xs, x.val < Usize.max) :
    ∃ w l r, ranges.lower_loop writer s out a b i = .ok (w,l,r) ∧
      w ++ interval l r = out ++ interval a b ++ xs.map UScalar.val := by
  induction xs generalizing out a b i with
  | nil =>
    have stop : ¬ i < s.len := by simpa using tail
    rw [ranges.lower_loop.eq_def]
    simp [stop]
  | cons x xs ih =>
    obtain ⟨lt,at_i,j,add,rest⟩ := slice_step tail
    obtain ⟨c,inc,eq⟩ := succ b room
    obtain ⟨room_x,small⟩ := List.forall_mem_cons.mp bounded
    rw [ranges.lower_loop.eq_def]
    simp only [ite_eq_left lt, at_i, inc, bind_ok]
    by_cases same : x = c
    · subst x
      obtain ⟨w,l,r,h,complete⟩ := ih out a c j rest (by omega) room_x small
      refine ⟨w,l,r,by simpa [add] using h, ?_⟩
      rw [complete, extend ordered eq]
      simp
    · obtain ⟨w,l,r,h,complete⟩ := ih (out ++ interval a b) x x j rest
        (Nat.le_refl _) room_x small
      have ne : (x != c) = true := bne_iff_ne.mpr same
      refine ⟨w,l,r,?_,?_⟩
      · simpa [ne, writer, add] using h
      · rw [complete, one]; simp

/-- Both native backends use this exact generator. The conclusion is list
    equality, so no sorting or distinctness premise is needed. -/
theorem ranges_correct (s : Slice Usize) (out : List Nat)
    (bounded : ∀ b ∈ s.val, b.val < Usize.max) :
    ranges.lower writer s out = .ok (out ++ s.val.map UScalar.val) := by
  unfold ranges.lower core.slice.Slice.is_empty
  cases h : s.val with
  | nil => simp [h]
  | cons x xs =>
    rw [h] at bounded
    obtain ⟨b,small⟩ := List.forall_mem_cons.mp bounded
    have at0 : s.index_usize 0#usize = .ok x := read_at (by simp [h])
    obtain ⟨w,l,r,step,complete⟩ := loop s out x x 1#usize xs (by simp [h])
      (Nat.le_refl _) b small
    rw [one] at complete
    have nonempty : s.length ≠ 0 := by simp [h]
    simp only [nonempty, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, at0, step]
    simp [writer, complete]

end GateStudy.RangeProof

#print axioms GateStudy.RangeProof.ranges_correct
