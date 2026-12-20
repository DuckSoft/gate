import Spec.Captures
import Loops
import Bounds

/-!
# Daemon Routing Bounds & Capture-Span Validation Proofs

Soundness and completeness proofs for the extracted daemon guards in
`src/routing/bounds.rs` (Step 6d):

- `bounds::check_spans` ↔ every 1-based span `(a, b)` is either `(0, 0)`
  (nonparticipating optional capture) or satisfies `1 ≤ a ≤ b ∧ b - 1 ≤ pathLen`,
  matching `Spec.Regex.Valid` on every decoded capture group.
- `bounds::check_route_id` ↔ `(id : Nat) < routeCount`.
- `bounds::check_group_slot` ↔ `slot < spanCount`.
-/

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.Spec

namespace GateStudy.BoundsProof

/-- Decode a 1-based Rust selector span `(a, b)` (where `(0, 0)` marks
    nonparticipation) into a 0-based `Option Spec.Span`. -/
def decodeSpan (ab : Usize × Usize) : Option Spec.Span :=
  if ab.1.val = 0 then none else some ⟨ab.1.val - 1, ab.2.val - 1⟩

private theorem sub_one_inv {x y : Usize} (h : (x - 1#usize : Result Usize) = .ok y) :
    1 ≤ x.val ∧ y.val = x.val - 1 := by
  change UScalar.sub x 1#usize = .ok y at h
  unfold UScalar.sub at h
  split at h
  · simp at h
  · simp at h
    subst y
    refine ⟨by scalar_tac, ?_⟩
    change (BitVec.ofNat System.Platform.numBits (x.val - 1)).toNat = x.val - 1
    rw [BitVec.toNat_ofNat]
    have hx := x.bv.isLt
    change x.val < 2 ^ System.Platform.numBits at hx
    exact Nat.mod_eq_of_lt (by omega)

private theorem check_spans_loop_iff (pathLen : Usize) (spans : Slice (Usize × Usize)) :
    ∀ d (i : Usize), spans.val.length - i.val = d →
      ∀ ok, bounds.check_spans_loop pathLen spans i = .ok ok →
        (ok = true ↔
          ∀ ab ∈ spans.val.drop i.val,
            (ab.1.val = 0 ∧ ab.2.val = 0) ∨
            (0 < ab.1.val ∧ ab.1.val ≤ ab.2.val ∧ ab.2.val - 1 ≤ pathLen.val)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd ok hrun
    rw [bounds.check_spans_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < spans.val.length := by scalar_tac
      obtain ⟨⟨a, b⟩, hget, hrun⟩ := bind_inv hrun
      have hdrop : spans.val.drop i.val = (a, b) :: spans.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hilt]
        have heq : spans.val[i.val] = (a, b) :=
          Option.some.inj (by rw [← read_inv hget, List.getElem?_eq_getElem hilt])
        rw [heq]
      rw [hdrop]
      change (if a = 0#usize then _ else _) = _ at hrun
      split at hrun
      · rename_i ha0
        have ha0v : a.val = 0 := by subst ha0; rfl
        split at hrun
        · rename_i hb0
          have hb0v : b.val = 0 := by subst hb0; rfl
          obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
          have hi2v : i2.val = i.val + 1 := next_inv hi2
          have hrec := ih (spans.val.length - i2.val) (by omega) i2 rfl ok hrun
          rw [hi2v] at hrec
          rw [hrec]
          simp [ha0v, hb0v]
        · rename_i hbne
          have hnotgt : ¬(a > 0#usize) := by scalar_tac
          simp only [hnotgt, ↓reduceIte, Result.ok.injEq] at hrun
          subst hrun
          simp only [Bool.false_eq_true, false_iff, not_forall, List.mem_cons]
          refine ⟨(a, b), .inl rfl, ?_⟩
          have hbne' : b.val ≠ 0 := fun h => hbne (UScalar.eq_of_val_eq (by simpa using h))
          dsimp only; omega
      · rename_i hane
        have hagt : a > 0#usize := by
          have : a.val ≠ 0 := fun h => hane (UScalar.eq_of_val_eq (by simpa using h))
          scalar_tac
        simp only [hagt, ↓reduceIte] at hrun
        split at hrun
        · rename_i hale
          obtain ⟨bm1, hbm1, hrun⟩ := bind_inv hrun
          have hbm1v := (sub_one_inv hbm1).2
          split at hrun
          · rename_i hble
            obtain ⟨i3, hi3, hrun⟩ := bind_inv hrun
            have hi3v : i3.val = i.val + 1 := next_inv hi3
            have hrec := ih (spans.val.length - i3.val) (by omega) i3 rfl ok hrun
            rw [hi3v] at hrec
            rw [hrec]
            have hgood : 0 < a.val ∧ a.val ≤ b.val ∧ b.val - 1 ≤ pathLen.val := by scalar_tac
            simp only [List.forall_mem_cons]
            exact ⟨fun h => ⟨.inr hgood, h⟩, fun h => h.2⟩
          · rename_i hbgt
            simp only [Result.ok.injEq] at hrun
            subst hrun
            simp only [Bool.false_eq_true, false_iff, not_forall, List.mem_cons]
            refine ⟨(a, b), .inl rfl, ?_⟩
            have : pathLen.val < b.val - 1 := by scalar_tac
            have : 0 < a.val := by scalar_tac
            dsimp only; omega
        · rename_i hagt_b
          simp only [Result.ok.injEq] at hrun
          subst hrun
          simp only [Bool.false_eq_true, false_iff, not_forall, List.mem_cons]
          refine ⟨(a, b), .inl rfl, ?_⟩
          have : b.val < a.val := by scalar_tac
          have : 0 < a.val := by scalar_tac
          dsimp only; omega
    · rename_i hge
      simp only [Result.ok.injEq] at hrun
      subst hrun
      have hnil : spans.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      simp [hnil]

theorem check_spans_iff (pathLen : Usize) (spans : Slice (Usize × Usize)) (ok : Bool)
    (h : bounds.check_spans pathLen spans = .ok ok) :
    ok = true ↔
      ∀ ab ∈ spans.val,
        (ab.1.val = 0 ∧ ab.2.val = 0) ∨
        (0 < ab.1.val ∧ ab.1.val ≤ ab.2.val ∧ ab.2.val - 1 ≤ pathLen.val) := by
  have h1 := check_spans_loop_iff pathLen spans spans.val.length 0#usize (by simp) ok h
  simpa [show (0#usize).val = 0 from rfl] using h1

theorem check_spans_valid (pathLen : Usize) (spans : Slice (Usize × Usize))
    (h : bounds.check_spans pathLen spans = .ok true) :
    ∀ ab ∈ spans.val, ∀ g, g ≠ 0 → Spec.Regex.Valid pathLen.val g (decodeSpan ab) := by
  intro ab hab g hg
  have hall := (check_spans_iff pathLen spans true h).mp rfl ab hab
  unfold decodeSpan
  rcases hall with ⟨ha0, _⟩ | ⟨hapos, hale, hble⟩
  · simp [ha0, Spec.Regex.Valid, hg]
  · have hne : ab.1.val ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Spec.Regex.Valid]
    omega

theorem check_route_id_iff (id : U32) (routeCount : Usize) (ok : Bool)
    (h : bounds.check_route_id id routeCount = .ok ok) :
    ok = true ↔ id.val < routeCount.val := by
  unfold bounds.check_route_id at h
  simp only [lift, bind_ok, Result.ok.injEq] at h
  subst h
  have hcast : (UScalar.cast .Usize id).val = id.val := by
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
    simp [UScalarTy.numBits]
  constructor
  · intro hlt
    have : (UScalar.cast .Usize id).val < routeCount.val := by scalar_tac
    omega
  · intro hlt
    have : (UScalar.cast .Usize id).val < routeCount.val := by omega
    scalar_tac

theorem check_group_slot_iff (slot spanCount : Usize) (ok : Bool)
    (h : bounds.check_group_slot slot spanCount = .ok ok) :
    ok = true ↔ slot.val < spanCount.val := by
  unfold bounds.check_group_slot at h
  simp only [Result.ok.injEq] at h
  subst h
  constructor <;> intro hlt <;> scalar_tac

#print axioms check_spans_iff
#print axioms check_spans_valid
#print axioms check_route_id_iff
#print axioms check_group_slot_iff

end GateStudy.BoundsProof
