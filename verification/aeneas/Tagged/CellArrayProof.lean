import Tagged.CellsProof
open Aeneas Aeneas.Std Aeneas.Std.WP
open GateStudy.PackedProof
namespace GateStudy.CellArrayProof

theorem byte_count (v size : Nat) : (bytes v size).length = size := by
  induction size generalizing v <;> simp [bytes, *]

def encode (size : Nat) (words : List U64) : List UInt8 :=
  words.flatMap fun w => bytes w.val size

theorem total (size : Nat) (ws : List U64) :
    (encode size ws).length = ws.length * size := by
  induction ws with
  | nil => simp [encode]
  | cons w ws ih =>
    change (bytes w.val size ++ encode size ws).length = _
    simp [byte_count,ih,Nat.add_mul,Nat.add_comm]

theorem stored {ws : List U64} {i : Nat} {w : U64} (hit : ws[i]? = some w)
    (size : Nat) :
    ((encode size ws).drop (i * size)).take size = bytes w.val size := by
  induction ws generalizing i with
  | nil => simp at hit
  | cons a ws ih =>
    change ((bytes a.val size ++ encode size ws).drop _).take _ = _
    cases i with
    | zero =>
      simp at hit
      subst a
      simp [byte_count]
    | succ i =>
      simp at hit
      rw [Nat.succ_mul,List.drop_append,List.drop_eq_nil_of_le (by simp [byte_count])]
      simpa [byte_count] using ih hit

/-- Packing and readback at any index of the table, with arbitrary
    earlier and later cells. The byte array is a concatenation of the
    low bytes of the words returned by the Rust bit-field encoder. -/
theorem index (t : Table) (ws : List U64) (data : t.data = encode t.size ws)
    (i : Nat) (w : U64) (hit : ws[i]? = some w)
    (lo hi : Usize) (s : U32) (same : t.shift = s.val)
    (shift : s.val < 64) (width : t.size ≤ 8) (low : lo.val < 2 ^ s.val)
    (fits : lo.val + 2 ^ s.val * hi.val < 256 ^ t.size)
    (write : cells.pack lo hi s = .ok w) :
    t.cell i = some (lo.val,hi.val) ∧ (cells.unpack w s ⦃ y => y = (lo,hi) ⦄) := by
  have check := CellsProof.roundtrip lo hi s shift low _ width fits
  have bits := CellsProof.pack lo hi s shift low
    (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) width))
  rw [write,spec_ok] at check bits
  refine ⟨read_cell _ _ _ _ (same ▸ low) (same ▸ fits) ?_ ?_,check.2⟩
  · rw [data,total]
    exact Nat.mul_le_mul_right _ (List.getElem?_eq_some_iff.mp hit).choose
  · rw [data,stored hit,same,bits]

#print axioms stored
#print axioms index
end GateStudy.CellArrayProof
