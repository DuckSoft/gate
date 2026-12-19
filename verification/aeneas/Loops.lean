import Aeneas

open Aeneas Aeneas.Std

namespace GateStudy.Loops
variable {T Y : Type}

theorem bind_inv {m : Result T} {f : T → Result Y} {v : Y}
    (h : Aeneas.Std.bind m f = .ok v) :
    ∃ x, m = .ok x ∧ f x = .ok v := by
  cases m <;> simp_all

theorem read_inv {xs : Slice T} {i : Usize} {x : T}
    (h : Slice.index_usize xs i = .ok x) : xs.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases at_i : xs.val[i.val]? <;> simp [at_i] at h
  simp [h]

theorem add_inv {x y z : Usize} (h : (x + y : Result Usize) = .ok z) : z.val = x.val + y.val := by
  change UScalar.add x y = Result.ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst z; simp

theorem next_inv {i j : Usize}
    (h : (i + 1#usize : Result Usize) = Result.ok j) : j.val = i.val + 1 := by
  exact add_inv h

theorem read_at {T : Type} {xs : Slice T} {i : Usize} {x : T}
    (h : xs.val[i.val]? = some x) : Slice.index_usize xs i = .ok x := by
  simp [Slice.index_usize, h]

theorem advance {T : Type} {xs : Slice T} {i : Usize} (h : i.val < xs.val.length) :
    ∃ j : Usize, (i + 1#usize : Result Usize) = Result.ok j ∧ j.val = i.val + 1 := by
  have room : i.val + (1#usize).val ≤ Usize.max := by
    have cap := xs.property
    simp
    omega
  change ∃ j, UScalar.add i 1#usize = Result.ok j ∧ _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  split <;> simp_all [Usize.max, Usize.numBits]; omega

theorem slice_step {T : Type} {s : Slice T} {i : Usize} {x : T} {xs : List T}
    (tail : s.val.drop i.val = x :: xs) :
    i < s.len ∧ s.index_usize i = .ok x ∧
      ∃ j : Usize, (i + 1#usize : Result Usize) = .ok j ∧ s.val.drop j.val = xs := by
  have len := congrArg List.length tail
  simp only [List.length_drop, List.length_cons] at len
  have inside : i.val < s.val.length := by omega
  obtain ⟨j,add,eq⟩ := advance (xs := s) inside
  refine ⟨by simpa using inside, read_at ?_, j,add,?_⟩
  · simpa using congrArg List.head? tail
  · rw [eq, ← List.drop_drop, tail]; rfl

end GateStudy.Loops
