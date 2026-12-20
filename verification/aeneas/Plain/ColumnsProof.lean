import Plain.PlainLayoutProof
open Aeneas Aeneas.Std GateStudy.Spec
namespace GateStudy.ColumnsProof

variable {K : Type} [BEq K] [LawfulBEq K] (key : UInt8 → K)

/-- Entry insertion order for the CLASS dictionary. Duplicate columns
    retain their first representative. -/
def insert (seen : List UInt8) (b : UInt8) :=
  if key b ∈ seen.map key then seen else seen ++ [b]

theorem present (seen : List UInt8) (b c : UInt8) :
    key c ∈ (insert key seen b).map key ↔ key c ∈ seen.map key ∨ key c = key b := by
  unfold insert
  split
  · rename_i known
    exact ⟨Or.inl,fun h => h.elim id (fun eq => eq.symm ▸ known)⟩
  · simp

theorem covers (xs seen : List UInt8) (c : UInt8) :
    key c ∈ (xs.foldl (insert key) seen).map key ↔
    key c ∈ seen.map key ∨ key c ∈ xs.map key := by
  induction xs generalizing seen with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,ih,present,List.map_cons,List.mem_cons,or_assoc]

theorem size (xs seen : List UInt8) :
    (xs.foldl (insert key) seen).length ≤ seen.length + xs.length := by
  induction xs generalizing seen with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,List.length_cons]
    apply Nat.le_trans (ih _)
    unfold insert
    split <;> simp
    omega

def alphabet := (List.range 128).map UInt8.ofNat
def representatives := alphabet.foldl (insert key) []

theorem count : (representatives key).length ≤ 128 := by
  simpa [alphabet,representatives] using size key alphabet []

theorem has {b : UInt8} (valid : Path.graphic b) :
    key b ∈ (representatives key).map key := by
  have lt : b.toNat < 128 := by simp [Path.graphic,UInt8.le_iff_toNat_le] at valid; omega
  apply (covers key _ _ _).mpr
  right
  exact List.mem_map_of_mem (show b ∈ alphabet from
    List.mem_map.mpr ⟨_,List.mem_range.mpr lt,by simp⟩)

theorem unique (xs seen : List UInt8) (nd : (seen.map key).Nodup) :
    ((xs.foldl (insert key) seen).map key).Nodup := by
  induction xs generalizing seen with
  | nil => exact nd
  | cons b bs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold insert
    split
    · exact nd
    · rename_i fresh
      simp [List.nodup_append,nd]
      simpa using fresh

/-- The value written to CLASS on insertion is the old index on a hit
    and the number of existing columns on a miss. -/
theorem stable (seen : List UInt8) (b : UInt8) (later : List UInt8) :
    ((later.foldl (insert key) (insert key seen b)).map key).idxOf (key b) =
      (seen.map key).idxOf (key b) := by
  have keep (current : List UInt8) (h : key b ∈ current.map key) :
      ((later.foldl (insert key) current).map key).idxOf (key b) =
      (current.map key).idxOf (key b) := by
    induction later generalizing current with
    | nil => rfl
    | cons c cs ih =>
      rw [List.foldl_cons,ih _ ((present key _ _ _).mpr (.inl h))]
      unfold insert
      split
      · rfl
      · rw [List.map_append,List.idxOf_append_of_mem h]
  rw [keep _ ((present key _ _ _).mpr (.inr rfl))]
  unfold insert
  split
  · rfl
  · rename_i fresh
    rw [List.map_append,List.idxOf_append,List.idxOf_eq_length fresh]
    simp [fresh]

#print axioms stable
#print axioms has
#print axioms count
#print axioms unique
end GateStudy.ColumnsProof
