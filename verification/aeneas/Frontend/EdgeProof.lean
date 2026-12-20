import Frontend.NetworkProof
import Frontend.BitProof
import TDFA.Wiring

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.TDFA.Fragment GateStudy.TDFA.Predicate
open GateStudy.TrieProof GateStudy.ClosureProof GateStudy.TableProof GateStudy.NetworkProof
open GateStudy.BitProof (ArcAt)

namespace GateStudy.EdgeProof

def label (p : Path128) (e : closure.Edge) : Rel Path128 := fun x y =>
  (y = x ∧ ∃ stop, (stop = true → x = p) ∧ enabled x.isEmpty stop e) ∨
  (∃ b, x ≠ p ∧ y = x ++ [b] ∧ accepts (mask b) e)

theorem always (p : Path128) : label p .Always = Eq := by
  funext x y
  apply propext
  simp [label,enabled,ClosureProof.accepts,eq_comm]

variable {g : Graph} {p : Path128} {mark : Label Nat Path128}

def Wired (g : Graph) (e : Nat × closure.Edge × Nat) :=
  ∃ u v : Usize, e.1 = u.val ∧ e.2.2 = v.val ∧ ArcAt g v u e.2.1

theorem fixed :
    network g p mark ↔ ∀ e, Wired g e → arc e.1 e.2.2 (label p e.2.1) mark := by
  constructor
  · rintro net ⟨i,e,j⟩ ⟨u,v,rfl,rfl,h⟩ x y seen (⟨rfl,stop,atEnd,eps⟩|⟨b,ne,rfl,byte⟩)
    · exact net.1 _ _ _ _ atEnd ((BitProof.step ..).mpr ⟨e,h,eps⟩) seen
    · exact net.2 _ _ _ _ ne ((BitProof.byte ..).mpr ⟨e,h,byte⟩) seen
  · intro ok
    constructor
    · intro x u v stop atEnd step seen
      obtain ⟨e,wire,h⟩ := (BitProof.step ..).mp step
      exact ok (u.val,e,v.val) ⟨u,v,rfl,rfl,wire⟩ x x seen (.inl ⟨rfl,stop,atEnd,h⟩)
    · intro x b u v ne edge seen
      obtain ⟨e,wire,h⟩ := (BitProof.byte ..).mp edge
      exact ok (u.val,e,v.val) ⟨u,v,rfl,rfl,wire⟩ x _ seen (.inr ⟨b,ne,rfl,h⟩)

def predicate (body : Thompson.Expr closure.Edge) (v n : Nat) :=
  Wiring.predicate .Always (.Bytes core.num.U128.MAX) body v n

/-- Purely structural. Other rules can add edges leaving the shared root
    but cannot inject an edge ending at the root or in this predicate. -/
structure Layout (g : Graph) (v : Usize) (body : Thompson.Expr closure.Edge) (n : Nat) : Prop where
  positive : 0 < v.val
  fresh : v.val < n
  emitted : ∀ e ∈ predicate body v.val n, Wired g e
  outside : ∀ e, Wired g e → e ∈ predicate body v.val n ∨
    Outside 0 v.val (Thompson.block n (Thompson.count body)) e.2.2

theorem recognize {v : Usize} {body n} (layout : Layout g v body n) (p : Path128) :
    finalAt g p v ↔ Search (label p (.Bytes core.num.U128.MAX))
      (Thompson.meaning (Wiring.interpret (label p) body)) [] p := by
  rw [NetworkProof.accepts]
  apply Wiring.recognizes (always p) layout.positive layout.fresh
  constructor
  · intro mark net e mem
    exact fixed.mp net e (layout.emitted _ mem)
  · intro mark seen outside
    apply fixed.mpr
    intro e wired
    rcases layout.outside e wired with h | h
    · exact seen e h
    · exact fun _ y _ _ => outside e.2.2 h y

#print axioms GateStudy.EdgeProof.recognize
end GateStudy.EdgeProof
