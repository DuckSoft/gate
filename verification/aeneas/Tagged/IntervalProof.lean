import Interval
import Loops

open Aeneas Aeneas.Std GateStudy.Loops
namespace GateStudy.IntervalProof

abbrev Window := core.ops.range.Range U8

def Narrows (a b : Window) : Prop :=
  b.start = a.start ∧ b.start.val < b.end.val ∧ b.end.val ≤ a.end.val

def Covers (a : Window) (i : Nat) := a.start.val ≤ i ∧ i < a.end.val

theorem restrict (a : Window) (lo hi : U8) (room : a.start.val < a.end.val)
    (candidate : a.start.val ≤ hi.val) :
    interval.restrict a lo hi ⦃ x =>
      Narrows a x.2 ∧ ∀ i, Covers x.2 i → (x.1 = true ↔ lo.val ≤ i ∧ i ≤ hi.val) ⦄ := by
  unfold interval.restrict
  split
  · step
    simp [Narrows,Covers,i_post,core.cmp.impls.OrdU8.min]
    split <;> simp_all <;> omega
  · simp [lift,Narrows,Covers,core.cmp.impls.OrdU8.min]
    have sat : (core.num.U8.saturating_add hi 1#u8).val = min 255 (hi.val + 1) := by
      change (BitVec.ofNat UScalarTy.U8.numBits (min (UScalar.max .U8) (hi.val + (1#u8).val))).toNat = _
      rw [BitVec.toNat_ofNat]
      simp [UScalarTy.numBits,U8.max,U8.numBits]
    have cap : a.end.val ≤ 255 := by scalar_tac
    split <;> simp_all <;> simp only [min_def] at * <;> grind

private theorem cast (b : U8) : (UScalar.cast .Usize b).val = b.val := by
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
  simp [UScalarTy.numBits]

private theorem route_loop (limit : U8) (next : Slice Usize) (start i last : Usize)
    (bounds : i.val ≤ limit.val)
    (run : interval.route_end_loop limit next start i = .ok last) :
    i.val ≤ last.val ∧ last.val ≤ limit.val ∧
    ∀ j, i.val ≤ j → j < last.val → next.val[j]? = next.val[start.val]? := by
  rw [interval.route_end_loop.eq_def] at run
  simp [lift] at run
  split at run
  · obtain ⟨x,read,h⟩ := bind_inv run
    obtain ⟨y,first,h⟩ := bind_inv h
    split at h
    · rename_i eq
      obtain ⟨k,add,rest⟩ := bind_inv h
      have inc := next_inv add
      obtain ⟨lo,hi,same⟩ := route_loop limit next start k last (by omega) rest
      refine ⟨by omega,hi,?_⟩
      intro j hj inside
      by_cases index : j = i.val
      · rw [index,read_inv read,read_inv first,eq]
      · exact same j (by omega) inside
    · simp at h; subst last; exact ⟨by omega,bounds,by intros; omega⟩
  · simp at run; subst last; exact ⟨by omega,bounds,by intros; omega⟩
termination_by Usize.max - i.val
decreasing_by scalar_tac

theorem route_end (a : Window) (next : Slice Usize) (last : Usize)
    (room : a.start.val < a.end.val)
    (run : interval.route_end a next = .ok last) :
    a.start.val < last.val ∧ last.val ≤ a.end.val ∧
    ∀ i, a.start.val ≤ i → i < last.val → next.val[i]? = next.val[a.start.val]? := by
  unfold interval.route_end at run
  simp [lift] at run
  obtain ⟨k,add,go⟩ := bind_inv run
  have inc := next_inv add
  rw [cast] at inc
  obtain ⟨lo,hi,eq⟩ := route_loop _ _ _ _ _ (by omega) go
  rw [cast] at eq
  refine ⟨by omega,hi,?_⟩
  intro i left right
  by_cases h : i = a.start.val
  · rw [h]
  · exact eq i (by omega) right

/-- A sparse transition supplies one candidate for the left endpoint.
    Earlier ranges end too soon. Later ranges start after this candidate.
    Every later byte in the shortened window gets the same answer. -/
theorem sparse {a b : Window} {lo hi : U8} {hit : Bool}
    (ordered : lo.val ≤ hi.val) (room : a.start.val < a.end.val) (candidate : a.start.val ≤ hi.val)
    (run : interval.restrict a lo hi = .ok (hit,b)) :
    Narrows a b ∧ ∀ i, Covers b i → i ≤ hi.val ∧ (hit = true ↔ lo.val ≤ i) := by
  have h := restrict a lo hi room candidate
  rw [run,WP.spec_ok] at h
  obtain ⟨narrow,constant⟩ := h
  simp only at narrow constant
  refine ⟨narrow,?_⟩
  intro i inside
  have same := constant i inside
  have bound : i ≤ hi.val := by
    by_contra no
    have covered : Covers b hi.val := by unfold Covers at *; rw [narrow.1]; omega
    exact no (same.mp ((constant _ covered).mpr ⟨ordered,Nat.le_refl _⟩)).2
  exact ⟨bound,by simpa [bound] using same⟩

#print axioms restrict
#print axioms route_end
#print axioms sparse
end GateStudy.IntervalProof
