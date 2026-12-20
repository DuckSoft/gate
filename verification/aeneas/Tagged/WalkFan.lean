import Tagged.WalkProof

open GateStudy.TDFA GateStudy.TDFA.Ordered
namespace GateStudy.WalkFan

variable {I B : Type} (dst : I → Op I B)

/-- A wide Thompson union can be represented by a left-associated binary
    fork tree. Synthetic nodes appear on the stack before every real child. -/
inductive Fan : I → List I → List I → Prop where
  | empty {q} (op : dst q = .fail) : Fan q [] []
  | one {q i} (op : dst q = .jump i id) : Fan q [] [i]
  | two {q i j} (op : dst q = .fork i j) : Fan q [] [i,j]
  | more {q a j aux alts} (op : dst q = .fork a j)
      (prev : Fan a aux alts) : Fan q (a::aux) (alts ++ [j])

variable [DecidableEq I] {dst}

theorem expand {q : I} {aux alts : List I} (fan : Fan dst q aux alts)
    (seen : List I) (saved : Option B) (t : B) (rest : List (Thread I B))
    {left : List I} (mem : q ∈ left) (ready : ∀ i ∈ aux, i ∈ left)
    (unique : (q::aux).Nodup) :
    ∃ after, after.Sublist left ∧ (∀ i ∉ aux, i ∈ after ↔ i ∈ left.erase q) ∧
      Stack.run dst left seen saved ((q,t)::rest) =
        Stack.run dst after seen saved (alts.map (fun i => (i,t)) ++ rest) := by
  induction fan generalizing left rest with
  | more op prev ih =>
    rename_i q a j aux alts
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp unique
    have survives (i) (h : i ∈ a::aux) : i ∈ left.erase q := by
      have ne : i ≠ q := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (ready i h)
    obtain ⟨after,sub,unchanged,eq⟩ := ih ((j,t)::rest) (survives a (by simp))
      (fun i hi => survives i (by simp [hi])) unique
    refine ⟨after,sub.trans (List.erase_sublist ..),?_,?_⟩
    · intro i outside
      simp at outside
      rw [unchanged i outside.2,List.mem_erase_of_ne outside.1]
    · rw [Stack.run]
      simpa [mem,op] using eq
  | _ =>
    refine ⟨left.erase _,List.erase_sublist ..,fun _ _ => Iff.rfl,?_⟩
    rw [Stack.run]
    simp_all


/-- Each real PC owns itself and the private fork nodes of its expansion. -/
structure Aligned (owner : I → I) (free left : List I) : Prop where
  distinct : left.Nodup
  unique : free.Nodup
  roots : ∀ i, owner i = i → (i ∈ left ↔ i ∈ free)
  forks : ∀ i, owner i ∈ free → i ∈ left

variable {owner : I → I} {free left : List I}

theorem Aligned.erase (a : Aligned owner free left) {q : I} (root : owner q = q) :
    Aligned owner (free.erase q) (left.erase q) := by
  refine ⟨a.distinct.erase _,a.unique.erase _,?_,?_⟩
  · intro i hi
    by_cases e : i = q
    · subst i
      have absent : q ∉ left.erase q := a.distinct.not_mem_erase
      exact iff_of_false absent a.unique.not_mem_erase
    rw [List.mem_erase_of_ne e,List.mem_erase_of_ne e,a.roots i hi]
  · intro i h
    have ne : i ≠ q := by
      rintro rfl
      rw [root] at h
      exact a.unique.not_mem_erase h
    exact (List.mem_erase_of_ne ne).mpr (a.forks i (List.mem_of_mem_erase h))


theorem Aligned.remove (a : Aligned owner free left) {q : I} (root : owner q = q)
    {aux after : List I} (privateNodes : ∀ i ∈ aux, owner i = q)
    (unique : (q::aux).Nodup) (sub : after.Sublist left)
    (unchanged : ∀ i ∉ aux, i ∈ after ↔ i ∈ left.erase q) :
    Aligned owner (free.erase q) after := by
  have next := a.erase root
  refine ⟨a.distinct.sublist sub,next.unique,?_,?_⟩
  · intro i hi
    have outside : i ∉ aux := by
      intro h
      have same := hi.symm.trans (privateNodes i h)
      exact (List.nodup_cons.mp unique).1 (same ▸ h)
    rw [unchanged i outside,next.roots i hi]
  · intro i hi
    have outside : i ∉ aux := by
      intro h
      rw [privateNodes i h] at hi
      exact a.unique.not_mem_erase hi
    exact (unchanged i outside).mpr (next.forks i hi)

theorem Aligned.union (a : Aligned owner free left) {q : I} (root : owner q = q)
    (mem : q ∈ free) {aux alts : List I} (fan : Fan dst q aux alts)
    (privateNodes : ∀ i ∈ aux, owner i = q) (unique : (q::aux).Nodup)
    (seen : List I) (saved : Option B) (t : B) (rest : List (Thread I B)) :
    ∃ after, Aligned owner (free.erase q) after ∧
      Stack.run dst left seen saved ((q,t)::rest) =
        Stack.run dst after seen saved (alts.map (fun i => (i,t)) ++ rest) := by
  have ready : ∀ i ∈ aux, i ∈ left := fun i hi =>
    a.forks i (by rw [privateNodes i hi]; exact mem)
  obtain ⟨after,sub,unchanged,eq⟩ := expand fan seen saved t rest
    ((a.roots q root).mpr mem) ready unique
  exact ⟨after,a.remove root privateNodes unique sub unchanged,eq⟩

#print axioms GateStudy.WalkFan.expand
end GateStudy.WalkFan
