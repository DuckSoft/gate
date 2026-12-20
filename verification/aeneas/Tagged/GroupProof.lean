import Tagged.ArmsProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.NativeProof GateStudy.HandoffProof
namespace GateStudy.GroupProof

/-- Source byte lists at the end of entry(key).or_default().push(b).
    Plain and tagged code start at different byte values. -/
def bucket {K : Type} [DecidableEq K] (key : Nat → K) (xs : List Nat) (k : K) :=
  xs.filter fun b => decide (key b = k)

variable {K L X : Type} [DecidableEq K]

theorem push (key : Nat → K) (xs : List Nat) (k : K) (b : Nat) :
    bucket key (xs ++ [b]) k =
      if key b = k then bucket key xs k ++ [b] else bucket key xs k := by
  by_cases eq : key b = k <;> simp [bucket,eq]

structure Grouped (base width : Nat) (block : Block L) (project : L × Command → X)
    (key : Nat → K) (render : K → X) where
  fallback : K
  keys : List K
  unique : keys.Nodup
  entries : ∀ k, k ∈ keys ↔ k ≠ fallback ∧ k ∈ (List.range' base width).map key
  defaultArm : project block.fallback = render fallback
  rows : List.Forall₂ (fun k a =>
    labels a = bucket key (List.range' base width) k ∧ project a.action = render k)
    keys block.arms

private theorem scan (key : Nat → K) (alphabet : List Nat) (project : L × Command → X)
    (render : K → X) (b : Nat) (valid : b ∈ alphabet)
    {ks : List K} {arms : List (Arm L)} (fallback : L × Command)
    (rows : List.Forall₂ (fun k a =>
      labels a = bucket key alphabet k ∧ project a.action = render k) ks arms)
    (found : key b ∈ ks ∨ project fallback = render (key b)) :
    project (fill b fallback arms) = render (key b) := by
  induction rows generalizing fallback with
  | nil => simpa [fill] using found
  | @cons k a ks arms head rows ih =>
    rw [fill]
    apply ih
    have test : b ∈ labels a ↔ key b = k := by simp [head.1,bucket,valid]
    by_cases eq : key b = k
    · rw [ite_eq_left (test.mpr eq),eq]
      exact .inr head.2
    · rw [ite_eq_right (mt test.mp eq)]
      simpa [eq] using found

theorem Grouped.correct {base width : Nat} {block : Block L} {project : L × Command → X}
    {key : Nat → K} {render : K → X} (g : Grouped base width block project key render)
    (b : Nat) (lo : base ≤ b) (hi : b < base + width) :
    project (fill b block.fallback block.arms) = render (key b) := by
  have valid : b ∈ List.range' base width := List.mem_range'.mpr
    ⟨b-base, by omega, by simp; omega⟩
  apply scan key _ project render b valid _ g.rows
  by_cases d : key b = g.fallback
  · exact .inr (d.symm ▸ g.defaultArm)
  · exact .inl ((g.entries _).mpr ⟨d,List.mem_map_of_mem valid⟩)

private theorem paired {Y Z : Type} {R : Y → Z → Prop} {ys zs} {z : Z}
    (h : List.Forall₂ R ys zs) (mem : z ∈ zs) : ∃ y ∈ ys, R y z := by
  induction h with
  | nil => simp at mem
  | cons hd tl ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,List.mem_cons_self,hd⟩
    · obtain ⟨y,hy,e⟩ := ih later
      exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

private theorem apart (key : Nat → K) (alphabet : List Nat) (project : L × Command → X)
    (render : K → X) {ks : List K} {arms : List (Arm L)}
    (rows : List.Forall₂ (fun k a =>
      labels a = bucket key alphabet k ∧ project a.action = render k) ks arms)
    (unique : ks.Nodup) : arms.Pairwise (fun a c => ∀ k ∈ labels a, k ∉ labels c) := by
  induction rows with
  | nil => simp
  | @cons k a ks arms head tail ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp unique
    refine List.pairwise_cons.mpr ⟨?_,ih nd⟩
    intro c mem b inA inC
    obtain ⟨j,hj,pair⟩ := paired tail mem
    rw [head.1,bucket,List.mem_filter] at inA
    have same := of_decide_eq_true inA.2
    rw [pair.1,bucket,List.mem_filter] at inC
    have other := of_decide_eq_true inC.2
    exact absent ((same.symm.trans other).symm ▸ hj)

theorem Grouped.choose_correct {base width : Nat} {block : Block L} {project : L × Command → X}
    {key : Nat → K} {render : K → X} (g : Grouped base width block project key render)
    (b : Nat) (lo : base ≤ b) (hi : b < base + width) :
    project (choose b block.fallback block.arms) = render (key b) := by
  rw [disjoint _ _ _ (apart _ _ _ _ g.rows g.unique)]
  exact g.correct b lo hi

#print axioms Grouped.choose_correct
#print axioms push
#print axioms Grouped.correct
end GateStudy.GroupProof
