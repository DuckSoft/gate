import Tagged.IntervalProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.IntervalProof
namespace GateStudy.DenseProof

private theorem inc {i j : U8}
    (h : (i + 1#u8 : Result U8) = .ok j) : j.val = i.val + 1 := by
  change UScalar.add i 1#u8 = Result.ok j at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst j
  simp

variable {S E : Type} (test : core.ops.function.FnMut S U8 (core.result.Result Bool E))
    (same : Nat → Prop)
    (spec : ∀ s b y t, test.call_mut s b = .ok (.Ok y,t) → (y = true ↔ same b.val))
include spec

private theorem loop (limit : U8) (s : S) (i last : U8) (bounds : i.val ≤ limit.val)
    (run : interval.dense_loop test limit s i = .ok (.Ok (),last)) :
    i.val ≤ last.val ∧ last.val ≤ limit.val ∧
    (∀ j, i.val ≤ j → j < last.val → same j) ∧
    (last.val < limit.val → ¬ same last.val) := by
  rw [interval.dense_loop.eq_def] at run
  simp at run
  split at run
  · obtain ⟨⟨out,t⟩,read,go⟩ := bind_inv run
    cases out with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at go
    | Ok y =>
      have answer := spec _ _ _ _ read
      cases y with
      | false =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at go
        subst last
        exact ⟨le_rfl,bounds,by intros; omega,fun _ h => Bool.false_ne_true (answer.mpr h)⟩
      | true =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at go
        obtain ⟨k,add,rest⟩ := bind_inv go
        have step := inc add
        obtain ⟨lo,hi,h,stop⟩ := loop limit t k last (by omega) rest
        refine ⟨by omega,hi,?_,stop⟩
        intro j left right
        by_cases eq : j = i.val
        · exact eq.symm ▸ answer.mp rfl
        · exact h j (by omega) right
  · simp at run; subst last; exact ⟨bounds,le_rfl,by intros; omega,by intros; omega⟩
termination_by U8.max - i.val
decreasing_by scalar_tac

/-- Every successful scan returns the longest initial run accepted by the
    comparison, including the representative which is never re-tested. -/
theorem longest (a b : Window) (s : S) (room : a.start.val < a.end.val)
    (first : same a.start.val)
    (run : interval.dense test a s = .ok (.Ok (),b)) :
    Narrows a b ∧ (∀ j, Covers b j → same j) ∧ (b.end.val < a.end.val → ¬ same b.end.val) := by
  unfold interval.dense at run
  obtain ⟨i,add,go⟩ := bind_inv run
  obtain ⟨⟨out,last⟩,scan,h⟩ := bind_inv go
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  have step := inc add
  obtain ⟨lo,hi,h,stop⟩ := loop test same spec a.end s i last (by omega) scan
  refine ⟨⟨rfl,by simp; omega,hi⟩,?_,stop⟩
  rintro j ⟨left,right⟩
  simp at left right
  by_cases eq : j = a.start.val
  · exact eq.symm ▸ first
  · exact h j (by omega) right

omit spec in
private theorem abort_loop (limit : U8) (s : S) (i last : U8) (e : E)
    (run : interval.dense_loop test limit s i = .ok (.Err e,last)) :
    last = limit ∧ ∃ t, ∃ j : U8, ∃ u, i.val ≤ j.val ∧ j.val < limit.val ∧
      test.call_mut t j = .ok (.Err e,u) := by
  rw [interval.dense_loop.eq_def] at run
  simp at run
  split at run
  · obtain ⟨⟨out,t⟩,read,go⟩ := bind_inv run
    cases out with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at go
      obtain ⟨rfl,rfl⟩ := go
      exact ⟨rfl,s,i,t,le_rfl,by omega,read⟩
    | Ok y =>
      cases y with
      | false => simp [core.result.Result.Insts.CoreOpsTry.branch] at go
      | true =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at go
        obtain ⟨k,add,rest⟩ := bind_inv go
        have step := inc add
        obtain ⟨eq,v,j,u,lo,hi,h⟩ := abort_loop limit t k last e rest
        exact ⟨eq,v,j,u,by omega,hi,h⟩
  · simp at run
termination_by U8.max - i.val
decreasing_by scalar_tac

omit spec in
/-- A returned error came from an in-bounds comparison. No shortened
    window escapes from a failed scan. -/
theorem abort (a b : Window) (s : S) (e : E)
    (run : interval.dense test a s = .ok (.Err e,b)) :
    b = a ∧ ∃ t, ∃ j : U8, ∃ u, a.start.val < j.val ∧ j.val < a.end.val ∧
      test.call_mut t j = .ok (.Err e,u) := by
  unfold interval.dense at run
  obtain ⟨i,add,go⟩ := bind_inv run
  obtain ⟨⟨out,last⟩,scan,h⟩ := bind_inv go
  simp at h
  obtain ⟨rfl,rfl⟩ := h
  have step := inc add
  obtain ⟨rfl,v,j,u,lo,hi,h⟩ := abort_loop test a.end s i last e scan
  exact ⟨rfl,v,j,u,by omega,hi,h⟩

#print axioms longest
#print axioms abort
end GateStudy.DenseProof
