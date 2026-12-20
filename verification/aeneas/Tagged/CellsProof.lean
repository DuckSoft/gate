import Cells
import Tagged.PackedProof
open Aeneas Aeneas.Std
namespace GateStudy.CellsProof

theorem pack (lo hi : Usize) (s : U32) (shift : s.val < 64)
    (low : lo.val < 2 ^ s.val)
    (fits : lo.val + 2 ^ s.val * hi.val < 2 ^ 64) :
    cells.pack lo hi s ⦃ x => x.val = lo.val + 2 ^ s.val * hi.val ⦄ := by
  unfold cells.pack
  step
  step
  step
  rw [UScalar.val_or,i_post,i2_post,i1_post,Nat.shiftLeft_eq]
  simp only [UScalar.cast_val_eq,U64.size,U64.numBits,UScalarTy.numBits]
  have h : hi.val ≤ 2 ^ s.val * hi.val := Nat.le_mul_of_pos_left _ (by simp)
  rw [Nat.mod_eq_of_lt (show lo.val < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show hi.val < 2 ^ 64 by omega),Nat.mul_comm,
    Nat.mod_eq_of_lt (show 2 ^ s.val * hi.val < 2 ^ 64 by omega),
    Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt low,Nat.add_comm]

theorem unpack (x : U64) (s : U32) (shift : s.val < 64)
    (low : x.val % 2 ^ s.val < Usize.size)
    (high : x.val / 2 ^ s.val < Usize.size) :
    cells.unpack x s ⦃ y => y.1.val = x.val % 2 ^ s.val ∧ y.2.val = x.val / 2 ^ s.val ⦄ := by
  unfold cells.unpack
  step
  have bound : 2 ^ s.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) shift
  have pos : 0 < 2 ^ s.val := by simp
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt
    (show 2 ^ s.val < U64.size by simpa [U64.size,U64.numBits] using bound)] at i_post
  step
  step
  step
  step
  step
  simp only [Usize.size,Usize.numBits] at low high
  rw [i3_post,i5_post,UScalar.cast_val_eq,UScalar.cast_val_eq,i2_post,i4_post,
    UScalar.val_and,i1_post,i_post,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt high⟩

theorem roundtrip (lo hi : Usize) (s : U32) (shift : s.val < 64)
    (low : lo.val < 2 ^ s.val) (size : Nat) (word : size ≤ 8)
    (fits : lo.val + 2 ^ s.val * hi.val < 256 ^ size) :
    cells.pack lo hi s ⦃ x =>
      PackedProof.little (PackedProof.bytes x.val size) = x.val ∧
      (cells.unpack x s ⦃ y => y = (lo, hi) ⦄) ⦄ := by
  have full := Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) word)
  apply Aeneas.Std.WP.spec_mono (pack lo hi s shift low full)
  intro x hx
  refine ⟨PackedProof.roundtrip _ _ (hx ▸ fits), ?_⟩
  have nz : 0 < 2 ^ s.val := by simp
  have l : x.val % 2 ^ s.val = lo.val := by simp [hx,Nat.mod_eq_of_lt low]
  have h : x.val / 2 ^ s.val = hi.val := by
    simp [hx,Nat.add_mul_div_left _ _ nz,Nat.div_eq_of_lt low]
  apply Aeneas.Std.WP.spec_mono (unpack x s shift (by rw [l]; scalar_tac) (by rw [h]; scalar_tac))
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  exact Prod.ext (UScalar.eq_of_val_eq (ha.trans l)) (UScalar.eq_of_val_eq (hb.trans h))

#print axioms pack
#print axioms unpack
#print axioms roundtrip
end GateStudy.CellsProof
