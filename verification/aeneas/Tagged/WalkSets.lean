import Tagged.WalkProof

open Aeneas Aeneas.Std GateStudy.WalkProof
namespace GateStudy.WalkSets

variable {I F E G : Type} [DecidableEq I]

/-- Observable effects of the two independent Rust sets. The inspector
    spends work even on a duplicate PC. The successor set never consults
    the PC set, even when both sets contain the same integer. -/
structure Adapter (code : I → walk.Action I) (inspect : Inspect I F E) (fresh : Fresh I G) where
  visited : F → I → Prop
  emitted : G → I → Prop
  budget : F → Nat
  visit : ∀ {f q i j a f'}, inspect.call_mut f (q,i,j) = .ok (.Ok a,f') →
    budget f' < budget f ∧
    (∀ p, visited f' p ↔ p = q ∨ visited f p) ∧
    (visited f q → a = .Skip) ∧ (¬ visited f q → a = code q)
  insert : ∀ {g q z g'}, fresh.call_mut g q = .ok (z,g') →
    (z = true ↔ ¬ emitted g q) ∧ (∀ p, emitted g' p ↔ p = q ∨ emitted g p)

variable {code : I → walk.Action I} {inspect : Inspect I F E} {fresh : Fresh I G}

def Adapter.callbacks (a : Adapter code inspect fresh) : Callbacks code inspect fresh where
  available f free := free.Nodup ∧ ∀ q, q ∈ free ↔ ¬ a.visited f q
  used g seen := ∀ q, q ∈ seen ↔ a.emitted g q
  budget := a.budget
  visit := by
    intro f free q i j action f' av h
    obtain ⟨less,updated,skip,emit⟩ := a.visit h
    refine ⟨less,⟨av.1.erase _,?_⟩,?_⟩
    · intro p
      rw [updated]
      by_cases eq : p = q
      · subst p
        exact iff_of_false av.1.not_mem_erase (fun miss => miss (Or.inl rfl))
      rw [List.mem_erase_of_ne eq,av.2 p,or_iff_right eq]
    · split
      · rename_i mem
        exact (emit ((av.2 q).mp mem)).symm
      · rename_i absent
        exact (skip (Classical.byContradiction fun miss => absent ((av.2 q).mpr miss))).symm
  insert := by
    intro g seen q z g' used h
    obtain ⟨bit,updated⟩ := a.insert h
    split
    · rename_i yes
      exact ⟨mt (used q).mp (bit.mp yes),fun p => by rw [updated,List.mem_cons,used p]⟩
    · rename_i no
      have old := Classical.byContradiction (mt bit.mpr no)
      refine ⟨(used q).mpr old,fun p => ?_⟩
      rw [updated,used p]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ old) id⟩

#print axioms GateStudy.WalkSets.Adapter.callbacks
end GateStudy.WalkSets
