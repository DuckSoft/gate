import Frontend.NumberedProof

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.TDFA.Fragment
open GateStudy.TrieProof GateStudy.ClosureProof GateStudy.TableProof GateStudy.EdgeProof
open GateStudy.Spec
open GateStudy.NumberedProof (Body)

namespace GateStudy.AlgebraProof

/-- Laws for matching existence only. None of the equations permits
    reordering the search that recovers the winning capture history. -/
inductive Equivalent : Body → Body → Prop where
  | refl (x) : Equivalent x x
  | symm {x y} : Equivalent x y → Equivalent y x
  | trans {x y z} : Equivalent x y → Equivalent y z → Equivalent x z
  | choice {x y u v} : Equivalent x y → Equivalent u v →
      Equivalent (.orElse x u) (.orElse y v)
  | sequence {x y u v} : Equivalent x y → Equivalent u v →
      Equivalent (.concat x u) (.concat y v)
  | iterate {x y} : Equivalent x y → Equivalent (.star x) (.star y)
  | left (x) : Equivalent (.concat (.atom .Always) x) x
  | right (x) : Equivalent (.concat x (.atom .Always)) x
  | swap (x y) : Equivalent (.orElse x y) (.orElse y x)
  | idem (x) : Equivalent (.orElse x x) x
  | alternatives (x y z) :
      Equivalent (.orElse (.orElse x y) z) (.orElse x (.orElse y z))
  | append (x y z) :
      Equivalent (.concat (.concat x y) z) (.concat x (.concat y z))
  | split {u v w : U128}
      (parts : ∀ b, accepts (mask b) (.Bytes w) = true ↔
        accepts (mask b) (.Bytes u) = true ∨ accepts (mask b) (.Bytes v) = true) :
      Equivalent (.orElse (.atom (.Bytes u)) (.atom (.Bytes v))) (.atom (.Bytes w))

def eval (p : Path128) (x : Body) := Thompson.meaning (Wiring.interpret (label p) x)

theorem Equivalent.preserves {x y} (eq : Equivalent x y) (p : Path128) : eval p x = eval p y := by
  unfold eval
  induction eq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | choice _ _ ih jh | sequence _ _ ih jh =>
    simp only [Wiring.interpret,Thompson.meaning,ih,jh]
  | iterate _ ih => simp only [Wiring.interpret,Thompson.meaning,ih]
  | left | right =>
    funext i j
    simp [Wiring.interpret,Thompson.meaning,always,Fragment.seq]
  | swap | idem | alternatives =>
    funext i j
    simp only [Wiring.interpret,Thompson.meaning,alt]
    grind
  | append =>
    funext i j
    simp only [Wiring.interpret,Thompson.meaning,Fragment.seq]
    grind
  | split parts =>
    funext i j
    simp only [Wiring.interpret,Thompson.meaning,alt,label,enabled,parts]
    grind

structure Layout (g : Graph) (v : Usize) (r : Regex.Program) where
  recognition : Body
  capture : Body
  base : Nat
  endId : Nat
  next : Nat
  graph : EdgeProof.Layout g v recognition base
  program : NumberedProof.Layout r capture endId next
  same : Equivalent capture recognition

theorem accepts {g v r} (w : Layout g v r) (p : Path128) :
    (Regex.search r (bytes p)).isSome = true ↔ finalAt g p v := by
  rw [NumberedProof.recognizes w.program,EdgeProof.recognize w.graph]
  exact congrArg (fun rel => Predicate.Search (label p NumberedProof.anyByte) rel [] p)
    (w.same.preserves p) |>.to_iff

#print axioms GateStudy.AlgebraProof.accepts
end GateStudy.AlgebraProof
