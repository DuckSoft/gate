import Tagged.CellArrayProof
open Aeneas Aeneas.Std
open GateStudy.PackedProof
namespace GateStudy.WidthProof

/-- Mathematical value of usize::BITS - n.leading_zeros(). -/
def bits (n : Nat) := if n = 0 then 0 else n.log2 + 1

def width (targets ops : Nat) :=
  ((bits (targets - 1) + bits (max ops 1) + 7) / 8).nextPowerOfTwo

theorem enough (n : Nat) : n < 2 ^ bits n := by
  unfold bits
  split
  · subst n; decide
  · exact Nat.lt_log2_self

/-- Addresses are zero-based. Operations include a separate no-op at
    zero, so their maximum is inclusive even for an empty operation set. -/
theorem fits {targets ops a op : Nat} (addr : a < targets) (program : op ≤ ops)
    (accepted : width targets ops ≤ 8) :
    let s := bits (targets - 1)
    s < 64 ∧ a < 2 ^ s ∧ a + 2 ^ s * op < 256 ^ width targets ops := by
  let s := bits (targets - 1)
  let h := bits (max ops 1)
  have pos : 0 < h := by simp [h,bits]
  have rounded : (s + h + 7) / 8 ≤ width targets ops := Nat.le_nextPowerOfTwo _
  have bound : s + h ≤ 8 * width targets ops := by omega
  have low : a < 2 ^ s := Nat.lt_of_le_of_lt (by omega) (enough (targets-1))
  have high : op < 2 ^ h := Nat.lt_of_le_of_lt (by omega) (enough (max ops 1))
  refine ⟨by change s < 64; omega,low,?_⟩
  calc
    a + 2 ^ s * op < 2 ^ s * (op+1) := by rw [Nat.mul_succ]; omega
    _ ≤ 2 ^ s * 2 ^ h := Nat.mul_le_mul_left _ high
    _ = 2 ^ (s+h) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ (8 * width targets ops) := Nat.pow_le_pow_right (by decide) bound
    _ = 256 ^ width targets ops := by rw [Nat.pow_mul]

theorem read (targets ops : Nat) (t : Table) (size : t.size = width targets ops)
    (accepted : t.size ≤ 8) (ws : List U64) (data : t.data = CellArrayProof.encode t.size ws)
    (i : Nat) (w : U64) (hit : ws[i]? = some w)
    (lo hi : Usize) (s : U32) (same : t.shift = s.val)
    (shift : s.val = bits (targets - 1)) (addr : lo.val < targets) (program : hi.val ≤ ops)
    (write : cells.pack lo hi s = .ok w) :
    t.cell i = some (lo.val,hi.val) ∧ (cells.unpack w s ⦃ y => y = (lo,hi) ⦄) := by
  obtain ⟨bound,low,full⟩ := fits addr program (size ▸ accepted)
  apply CellArrayProof.index t ws data i w hit lo hi s same _ accepted _ _ write
  · rwa [shift]
  · rwa [shift]
  · rwa [shift,size]

#print axioms fits
#print axioms read
end GateStudy.WidthProof
