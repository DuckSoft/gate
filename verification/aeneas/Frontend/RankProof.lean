import Frontend.PriorityProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.Spec.Routing
open GateStudy.PriorityProof
namespace GateStudy.RankProof

variable {n : Nat} (rs : Rules n)

/-- The reference order is a stable sort by kind and descending encoded length.
    KeyProof shows the equivalence with the explicit declaration index tie-break. -/
def le (i j : Fin n) : Bool :=
  let a := (rs i).matcher
  let b := (rs j).matcher
  decide (kind a < kind b ∨ (kind a = kind b ∧ depth b ≤ depth a))

def ranked := (List.finRange n).mergeSort (le rs)

theorem covers (i : Fin n) : i ∈ ranked rs :=
  (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_finRange i)

theorem unique : (ranked rs).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange n)

def slot {T : Type} (rows : Slice T) {row : Fin n → T}
    (layout : rows.val = (ranked rs).map row) (i : Fin n) : Usize :=
  Usize.ofNatCore ((ranked rs).idxOf i) (by
    have below := List.idxOf_lt_length_iff.mpr (covers rs i)
    have cap := rows.property
    rw [layout,List.length_map] at cap
    simp [Usize.max, Usize.numBits] at cap
    change (ranked rs).idxOf i < 2 ^ System.Platform.numBits
    omega)

theorem indices {T : Type} (rows : Slice T) {row : Fin n → T}
    (layout : rows.val = (ranked rs).map row) :
    (ranked rs).map (fun i => (slot rs rows layout i).val) =
      List.range' 0 (ranked rs).length := by
  apply List.ext_getElem
  · simp
  · intro i h g
    rw [List.getElem_map,List.getElem_range']
    simp [slot,(unique rs).idxOf_getElem]

theorem ordered : (ranked rs).Pairwise (earlier rs) := by
  have trans : ∀ i j k, le rs i j → le rs j k → le rs i k := by
    intro i j k
    simp only [le,decide_eq_true_eq]
    omega
  have total : ∀ i j, (le rs i j || le rs j i) = true := by
    intro i j
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    omega
  have sort := List.pairwise_mergeSort (List.zipIdxLE_trans trans)
    (List.zipIdxLE_total total) (List.finRange n).zipIdx
  have nd : (ranked rs).Pairwise (· ≠ ·) := unique rs
  unfold ranked at nd ⊢
  rw [← List.mergeSort_zipIdx,List.pairwise_map] at nd ⊢
  have index (x : Fin n × Nat)
      (mem : x ∈ (List.finRange n).zipIdx.mergeSort (List.zipIdxLE (le rs))) :
      x.1.val = x.2 := by
    obtain ⟨i,k⟩ := x
    have eq := (List.mem_zipIdx ((List.mergeSort_perm _ _).mem_iff.mp mem)).2.2
    simp [eq]
  refine (sort.and nd).imp_of_mem ?_
  intro a b ma mb h
  obtain ⟨cmp,ne⟩ := h
  have ia := index a ma
  have ib := index b mb
  have diff : a.1.val ≠ b.1.val := fun eq => ne (Fin.ext eq)
  simp only [List.zipIdxLE,le,decide_eq_true_eq] at cmp
  unfold earlier
  split at cmp <;> try split at cmp
  all_goals simp at cmp
  all_goals omega

#print axioms covers
#print axioms indices
#print axioms ordered
end GateStudy.RankProof
