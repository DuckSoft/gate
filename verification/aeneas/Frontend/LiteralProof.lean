import Frontend.BitProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.TableProof GateStudy.ClosureProof
open GateStudy.TrieProof GateStudy.BitProof

namespace GateStudy.LiteralProof

inductive Built (g : Graph) : Path.Bytes → Usize → Prop
  | root {r : Usize} (fresh : r ≠ 0#usize)
      (arcs : ∀ u e, ArcAt g r u e ↔ u = 0#usize ∧ e = .Start) : Built g [] r
  | child {k r v} (prior : Built g k r) (fresh : v ≠ 0#usize) (c : U8) (m : U128)
      (run : closure.bit c = .ok m)
      (arcs : ∀ u e, ArcAt g v u e ↔ u = r ∧ e = .Bytes m) :
      Built g (k ++ [UInt8.ofNat c.val]) v

variable {g : Graph} {k : Path.Bytes} {v : Usize} {ext : Bool}

theorem Built.trie (built : Built g k v) : Trie g k v := by
  induction built with
  | root fresh arcs =>
    apply Trie.root fresh
    · intro a z u; simp [step,arcs,enabled,and_comm]
    · intro b u; simp [byte,arcs,accepts]
  | child _ fresh c m run arcs ih =>
    apply Trie.child ih fresh
    · intro a z u; simp [step,arcs,enabled]
    · intro b u; simp [byte,arcs,BitProof.singleton _ _ run]

def offered (e : closure.Edge) (extra : Option closure.Edge) (x : closure.Edge) :=
  x = e ∨ extra = some x

structure Terminal (g : Graph) (k : Path.Bytes) (ext : Bool) (v : Usize) where
  atKey : Usize
  chain : Built g k atKey
  fresh : v ≠ 0#usize
  e : closure.Edge
  extra : Option closure.Edge
  edges : closure.literal_edges ext (decide (k.getLast? = some 47)) = .ok (e,extra)
  arcs : ∀ u x, ArcAt g v u x ↔
    (u = v ∧ x = .Bytes core.num.U128.MAX) ∨ (u = atKey ∧ offered e extra x)

private theorem ends {e : closure.Edge} {extra : Option closure.Edge}
    (run : closure.literal_edges ext (decide (k.getLast? = some 47)) = .ok (e,extra)) :
    (∀ a z, (∃ x, offered e extra x ∧ enabled a z x) ↔
      z = true ∨ (ext = true ∧ k.getLast? = some 47)) ∧
    (∀ b : Fin 128, (∃ x, offered e extra x ∧ accepts (mask b) x) ↔
      ext = true ∧ k.getLast? ≠ some 47 ∧ char b = 47) := by
  cases ext <;> by_cases h : k.getLast? = some 47 <;> simp [closure.literal_edges,h] at run
  all_goals try
    obtain ⟨rfl,rfl⟩ := run
    simp [offered,enabled,accepts,h]
  obtain ⟨m,get,eq⟩ := GateStudy.Loops.bind_inv run
  simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  simp [offered,or_and_right,exists_or,enabled,h,BitProof.singleton _ _ get]
  intro b miss; contradiction

def Terminal.literal (t : Terminal g k ext v) : Literal g k ext v := by
  refine ⟨t.atKey,t.chain.trie,t.fresh,?_,?_⟩
  · intro a z u
    rw [step,← (ends t.edges).1 a z]
    simp only [t.arcs,or_and_right,exists_or]
    simp [enabled]
  · intro b u
    rw [byte,← (ends t.edges).2]
    simp only [t.arcs,or_and_right,exists_or]
    simp [BitProof.all]

#print axioms Built.trie
#print axioms Terminal.literal
end GateStudy.LiteralProof
