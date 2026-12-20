import Frontend.TrieProof

open Aeneas Aeneas.Std GateStudy.TableProof GateStudy.ClosureProof
namespace GateStudy.BitProof

theorem bit (b : U8) : closure.bit b ⦃ m =>
    m.val = if b.val < 128 then 2 ^ b.val else 0 ⦄ := by
  unfold closure.bit
  split
  · have big : ¬b.val < 128 := by scalar_tac
    simp [big]
  · rename_i small
    have lt : b.val < 128 := by scalar_tac
    have room : 2 ^ b.val < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) lt
    step
    simp [lt,m_post,Nat.shiftLeft_eq,U128.size,U128.numBits]
    exact room

theorem select (b c : Fin 128) :
    accepts (mask b) (.Bytes (mask c)) = true ↔ b = c := by
  have equal : (2 ^ c.val &&& 2 ^ b.val : Nat) = if b = c then 2 ^ b.val else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    split <;> simp [Nat.testBit_two_pow] <;> grind
  simp [accepts,mask,equal]

open GateStudy.TrieProof GateStudy.Spec

theorem singleton (c : U8) (m : U128) (run : closure.bit c = .ok m) (b : Fin 128) :
    accepts (mask b) (.Bytes m) = true ↔ char b = UInt8.ofNat c.val := by
  have post := bit c
  rw [run,WP.spec_ok] at post
  have bound : c.val < 256 := by scalar_tac
  have bc : b.val < 256 := by omega
  rw [← UInt8.toNat_inj]
  change _ ↔ b.val % 256 = c.val % 256
  rw [Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt bc]
  split at post
  · rename_i lt
    have eq : m = mask ⟨c.val,lt⟩ := UScalar.eq_of_val_eq post
    rw [eq,select]
    exact Fin.ext_iff
  · simp [accepts,post]; omega

theorem all (b : Fin 128) :
    accepts (mask b) (.Bytes core.num.U128.MAX) = true := by
  have small : (mask b).val < 2 ^ 128 := by
    simp only [mask,UScalar.ofNatCore_val_eq]
    exact Nat.pow_lt_pow_right (by decide) b.isLt
  unfold accepts
  change ((2 ^ 128 - 1 : Nat) &&& (mask b).val != 0) = true
  rw [Nat.and_comm,Nat.and_two_pow_sub_one_of_lt_two_pow small]
  simp [mask]

def ArcAt (g : Graph) (v u : Usize) (e : closure.Edge) :=
  ∃ row, g.val[u.val]? = some row ∧ (e,v) ∈ row.val

theorem step (g : Graph) (v u : Usize) (a z : Bool) :
    Step g a z u v ↔ ∃ e, ArcAt g v u e ∧ enabled a z e := by
  simp [Step,children,ArcAt]
  grind

theorem byte (g : Graph) (v u : Usize) (b : Fin 128) :
    ByteEdge g (mask b) u v ↔ ∃ e, ArcAt g v u e ∧ accepts (mask b) e := by
  simp [ByteEdge,hits,ArcAt]
  grind

#print axioms bit
#print axioms select
#print axioms singleton
#print axioms all
end GateStudy.BitProof
