import Frontend.PrefixProof
import Frontend.AlgebraProof
import Frontend.LiteralProof
import Frontend.BasisProof

open Aeneas Aeneas.Std GateStudy.TrieProof GateStudy.PruningProof
open GateStudy.ClosureProof GateStudy.Spec GateStudy.Spec.Routing

namespace GateStudy.LanguageProof

def Main (g : Graph) (v : Usize) : Matcher → Prop
  | .exact key => Nonempty (LiteralProof.Terminal g (Path.literal key) false v)
  | .prefixPath key => Nonempty (LiteralProof.Terminal g (Path.literal key) true v)
  | .pattern r _ =>
      Nonempty (BasisProof.Basis g v r) ∨
      Nonempty (AlgebraProof.Layout g v r) ∨
      (∀ p : Path128, (Regex.search r (bytes p)).isSome = true ↔ finalAt g p v)

def Excluded (g : Graph) (k : Path.Bytes) (v : Usize) : Prop :=
  Marker g k v ∨ Nonempty (PrefixProof.Exclusion g k v)

theorem Excluded.finish {g k v} (h : Excluded g k v) (p : Path128) :
    finalAt g p v ↔ k.isPrefixOf (bytes p) = true := by
  rcases h with direct | witness
  · exact direct.finish p
  · obtain ⟨compiled⟩ := witness
    rw [List.isPrefixOf_iff_prefix]
    exact compiled.finish p

theorem pattern {rows : AllocationProof.Adj} {xs r gs body capture d base} {v : Usize}
    (done : EmissionProof.Built rows xs) (mem : (v.val,body) ∈ xs)
    (program : NumberedProof.Layout r capture d base)
    (laws : AlgebraProof.Equivalent capture body) :
    Main rows.slice v (.pattern r gs) := by
  obtain ⟨_,_,view,built⟩ := done
  exact .inr (.inl ⟨⟨body,capture,_,_,_,AllocationProof.layout view built mem,program,laws⟩⟩)

theorem patternDirect {rows : AllocationProof.Adj} {xs r gs body} {v : Usize}
    (done : EmissionProof.Built rows xs) (mem : (v.val,body) ∈ xs)
    (equiv : ∀ p : Path128, (Regex.search r (bytes p)).isSome = true ↔
      TDFA.Predicate.Search (EdgeProof.label p NumberedProof.anyByte)
        (TDFA.Thompson.meaning (TDFA.Wiring.interpret (EdgeProof.label p) body)) [] p) :
    Main rows.slice v (.pattern r gs) := by
  obtain ⟨_,_,view,built⟩ := done
  refine .inr (.inr fun p => ?_)
  rw [EdgeProof.recognize (AllocationProof.layout view built mem)]
  exact equiv p

structure RuleLayout (g : Graph) (row : priority.Predicate) (r : Rule) : Prop where
  main : Main g row.accept r.matcher
  exclude : List.Forall₂ (fun s v => Excluded g (Path.literal s) v) r.exclude row.exclusions.val

variable {g : Graph} {row : priority.Predicate} {r : Rule} {p : Path128}

private theorem exclusions {xs : List String} {vs : List Usize}
    (pairs : List.Forall₂ (fun s v => Excluded g (Path.literal s) v) xs vs) :
    (xs.any fun s => (Path.literal s).isPrefixOf (bytes p)) = true ↔
      ∃ v ∈ vs, finalAt g p v := by
  induction pairs with
  | nil => simp
  | cons m _ ih =>
    simp only [List.any_cons,Bool.or_eq_true,ih,List.mem_cons,or_and_right,exists_or,
      exists_eq_left,m.finish]

theorem eligible_iff (layout : RuleLayout g row r) (valid : Path.Canonical (bytes p)) :
    (matchRule (bytes p) r).isSome = true ↔
      finalAt g p row.accept ∧ ¬ ∃ v ∈ row.exclusions.val, finalAt g p v := by
  rw [← exclusions layout.exclude]
  unfold matchRule
  split
  · rename_i blocked
    simp [blocked]
  · rename_i clear
    rw [and_iff_left clear]
    have main := layout.main
    cases h : r.matcher with
    | exact key =>
      rw [h] at main
      obtain ⟨t⟩ := main
      simp [t.literal.finish,eq_comm (a := Path.literal key)]
    | prefixPath key =>
      rw [h] at main
      obtain ⟨t⟩ := main
      simp [t.literal.finish,TrieProof.segment]
    | pattern re gs =>
      rw [h] at main
      rcases main with sim | layout | direct
      · obtain ⟨w⟩ := sim
        exact BasisProof.accepts w p valid
      · obtain ⟨w⟩ := layout
        exact AlgebraProof.accepts w p
      · exact direct p

#print axioms GateStudy.LanguageProof.pattern
#print axioms GateStudy.LanguageProof.patternDirect
#print axioms eligible_iff
end GateStudy.LanguageProof
