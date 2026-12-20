import Tagged.WalkFan

open GateStudy.TDFA GateStudy.TDFA.Ordered GateStudy.WalkFan
namespace GateStudy.WalkBytes

variable {I B : Type} (dst : I → Op I B)

/-- A single sparse or dense transition lookup can stand for multiple
    private byte tests. At any lookahead at most one leaf may consume. -/
inductive Tree : I → List I → Option I → Prop where
  | miss {q} (h : dst q = .fail) : Tree q [] none
  | hit {q i} (h : dst q = .consume i) : Tree q [] (some i)
  | fork {q a b xs ys l r} (h : dst q = .fork a b)
      (left : Tree a xs l) (right : Tree b ys r) (disjoint : l = none ∨ r = none) :
      Tree q ((a::xs) ++ (b::ys)) (l.or r)

variable [DecidableEq I] {dst}

def resume (answer : Option I) (seen : List I) (t : B)
    (k : List I → Frontier I B) : Frontier I B :=
  match answer with
  | none => k seen
  | some i =>
    if i ∈ seen then k seen
    else ⟨(i,t)::(k (i::seen)).pending,(k (i::seen)).saved⟩

private theorem sequence (a b : Option I) (seen : List I) (t : B)
    (k : List I → Frontier I B) (disjoint : a = none ∨ b = none) :
    resume a seen t (fun s => resume b s t k) = resume (a.or b) seen t k := by
  rcases disjoint with rfl | rfl
  · rfl
  · cases a <;> rfl

theorem evaluate {q : I} {aux : List I} {answer : Option I}
    (tree : Tree dst q aux answer) {left : List I}
    (ready : ∀ i ∈ q::aux, i ∈ left) (unique : (q::aux).Nodup) :
    ∃ after, after.Sublist (left.erase q) ∧ (∀ i ∉ q::aux, i ∈ after ↔ i ∈ left) ∧
      ∀ (saved : Option B) (t : B) (rest : List (Thread I B)) (seen : List I),
        Stack.run dst left seen saved ((q,t)::rest) =
          resume answer seen t (fun s => Stack.run dst after s saved rest) := by
  induction tree generalizing left with
  | fork h l r separate ihL ihR =>
    rename_i q a b xs ys x y
    have mem := ready q (by simp)
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp unique
    obtain ⟨ndL,ndR,apart⟩ := List.nodup_append.mp unique
    have survives (i) (hi : i ∈ (a::xs) ++ (b::ys)) : i ∈ left.erase q := by
      have ne : i ≠ q := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (ready i (List.mem_cons_of_mem _ hi))
    obtain ⟨mid,sub,eq,runL⟩ := ihL (fun i hi => survives i (List.mem_append_left _ hi)) ndL
    have readyR : ∀ i ∈ b::ys, i ∈ mid := by
      intro i hi
      have outside : i ∉ a::xs := fun hx => apart i hx i hi rfl
      exact (eq i outside).mpr (survives i (List.mem_append_right _ hi))
    obtain ⟨after,sub',eq',runR⟩ := ihR readyR ndR
    refine ⟨after,(sub'.trans (List.erase_sublist ..)).trans (sub.trans (List.erase_sublist ..)),?_,?_⟩
    · intro i outside
      rw [List.mem_cons,List.mem_append,not_or,not_or] at outside
      rw [eq' i outside.2.2,eq i outside.2.1,List.mem_erase_of_ne outside.1]
    · intro saved t rest seen
      rw [Stack.run,dite_eq_left mem,h]
      change Stack.run dst (left.erase q) seen saved ((a,t)::(b,t)::rest) = _
      rw [runL,← sequence _ _ _ _ _ separate]
      exact congrArg (resume x seen t) (funext (runR saved t rest))
  | miss h =>
    rename_i q
    refine ⟨left.erase q,List.Sublist.refl _,?_,?_⟩
    · intro i outside
      simp at outside
      exact List.mem_erase_of_ne outside
    · intro saved t rest seen
      rw [Stack.run,dite_eq_left (ready _ (by simp)),h]
      rfl
  | hit h =>
    rename_i q i
    refine ⟨left.erase q,List.Sublist.refl _,?_,?_⟩
    · intro i outside
      simp at outside
      exact List.mem_erase_of_ne outside
    · intro saved t rest seen
      rw [Stack.run,dite_eq_left (ready _ (by simp)),h]
      rfl

def Lookup (owner : I → I) (dst : I → Op I B) (q : I) (answer : Option I) :=
  ∃ aux, Tree dst q aux answer ∧ (∀ i ∈ aux, owner i = q) ∧ (q::aux).Nodup

theorem lookup {owner : I → I} {q : I} {answer : Option I} {free left : List I}
    (table : Lookup owner dst q answer) (a : Aligned owner free left)
    (root : owner q = q) (mem : q ∈ free) :
    ∃ after, Aligned owner (free.erase q) after ∧
      ∀ (saved : Option B) (t : B) (rest : List (Thread I B)) (seen : List I),
        Stack.run dst left seen saved ((q,t)::rest) =
          resume answer seen t (fun s => Stack.run dst after s saved rest) := by
  obtain ⟨aux,tree,priv,unique⟩ := table
  have ready : ∀ i ∈ q::aux, i ∈ left := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact (a.roots _ root).mpr mem
    exact a.forks i (by rw [priv i h]; exact mem)
  obtain ⟨after,sub,eq,run⟩ := evaluate tree ready unique
  refine ⟨after,a.remove root priv unique (sub.trans (List.erase_sublist ..)) ?_,run⟩
  intro i outside
  by_cases same : i = q
  · subst i
    exact iff_of_false (fun h => a.distinct.not_mem_erase (sub.subset h)) a.distinct.not_mem_erase
  rw [eq i (by simp [same,outside]),List.mem_erase_of_ne same]

#print axioms GateStudy.WalkBytes.lookup
end GateStudy.WalkBytes
