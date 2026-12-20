import Frontend.PatternProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.TrieProof
open GateStudy.ClosureProof GateStudy.PruningProof GateStudy.TableProof GateStudy.SubsetProof
open GateStudy.TDFA.Recognize
namespace GateStudy.BasisProof

/-- Split the implicit restart and sticky success out of the pending PCs.
    Each transition now distributes over unions, including the empty set. -/
inductive Point (r : Regex.Program) where
  | restart
  | accepted
  | pc (q : PC r)

variable {r : Regex.Program}

def expand (s : State r) : Nodes (Point r)
  | .restart => True
  | .accepted => s.done
  | .pc q => s.pending q

def launch (r : Regex.Program) : Point r → PC r → Prop
  | .restart, q => q = r.entry
  | .accepted, _ => False
  | .pc p, q => q = p

def final (start stop : Bool) (x : Point r) :=
  x = .accepted ∨ ∃ q, launch r x q ∧ Accept r start stop q

def edge (start : Bool) (b : UInt8) (x : Point r) : Point r → Prop
  | .restart => x = .restart
  | .accepted => final start false x
  | .pc d => ∃ q, launch r x q ∧ Move r start q b d

def hits {X : Type} (xs test : Nodes X) := ∃ x, xs x ∧ test x

private theorem offered_iff (s : State r) (q : PC r) :
    offered s q ↔ ∃ x, expand s x ∧ launch r x q := by
  constructor
  · rintro (p|p)
    · exact ⟨.pc q,p,rfl⟩
    · exact ⟨.restart,trivial,p⟩
  · rintro ⟨x,a,h⟩
    cases x with
    | restart => exact .inr h
    | accepted => contradiction
    | pc p => obtain rfl : q = p := h; exact .inl a

theorem finish_iff (s : State r) (start stop : Bool) :
    finish start stop s ↔ hits (expand s) (final start stop) := by
  constructor
  · rintro (done|⟨q,h,ok⟩)
    · exact ⟨.accepted,done,.inl rfl⟩
    · obtain ⟨x,a,b⟩ := (offered_iff s q).mp h
      exact ⟨x,a,.inr ⟨q,b,ok⟩⟩
  · rintro ⟨x,a,rfl|⟨q,b,ok⟩⟩
    · exact .inl a
    · exact .inr ⟨q,(offered_iff s q).mpr ⟨x,a,b⟩,ok⟩

theorem step_eq (s : State r) (start : Bool) (b : UInt8) :
    expand (advance start s b) = image (edge start b) (expand s) := by
  funext x
  apply propext
  cases x with
  | restart => exact iff_of_true trivial ⟨.restart,trivial,rfl⟩
  | accepted => exact finish_iff s start false
  | pc d =>
    constructor
    · rintro ⟨q,h,go⟩
      obtain ⟨v,a,t⟩ := (offered_iff s q).mp h
      exact ⟨v,a,q,t,go⟩
    · rintro ⟨v,a,q,t,go⟩
      exact ⟨q,(offered_iff s q).mpr ⟨v,a,t⟩,go⟩


def unionOf {I X : Type} (row : I → Nodes X) (used : Nodes I) : Nodes X :=
  fun x => ∃ i, used i ∧ row i x

variable {I J X : Type}

private theorem compose (row : J → Nodes X) (next : I → Nodes J) (used : Nodes I) :
    unionOf (fun i => unionOf row (next i)) used = unionOf row (unionOf next used) := by
  funext x
  apply propext
  constructor
  · rintro ⟨i,h,j,w,f⟩
    exact ⟨j,⟨i,h,w⟩,f⟩
  · rintro ⟨j,⟨i,h,w⟩,f⟩
    exact ⟨i,h,j,w,f⟩

private theorem distributes (e : X → X → Prop) (row : I → Nodes X)
    (next : I → Nodes J) (target : J → Nodes X)
    (localStep : ∀ i, image e (row i) = unionOf target (next i)) (used : Nodes I) :
    image e (unionOf row used) = unionOf target (unionOf next used) := by
  rw [← compose]
  simp only [← localStep]
  funext x
  apply propext
  constructor
  · rintro ⟨v,⟨i,h,w⟩,f⟩
    exact ⟨i,h,v,w,f⟩
  · rintro ⟨i,h,v,w,f⟩
    exact ⟨v,⟨i,h,w⟩,f⟩

private theorem observes (test : Nodes X) (row : I → Nodes X) (used : Nodes I) :
    hits (unionOf row used) test ↔ ∃ i, used i ∧ hits (row i) test := by
  constructor
  · rintro ⟨v,⟨i,h,w⟩,f⟩
    exact ⟨i,h,v,w,f⟩
  · rintro ⟨i,h,v,w,f⟩
    exact ⟨v,⟨i,h,w⟩,f⟩

/-- Two nondeterministic machines may split a class, merge alternatives
    or omit capture writes differently. Require agreement on a family of
    paired frontiers closed under unions, without a bijection of nodes. -/
structure Basis (g : Graph) (v : Usize) (r : Regex.Program) where
  count : Bool → Nat
  graph : ∀ start, Fin (count start) → Nodes Usize
  regex : ∀ start, Fin (count start) → Nodes (Point r)
  roots : Nodes (Fin (count true))
  initGraph : SubsetProof.initial g = unionOf (graph true) roots
  initRegex : expand (TDFA.Recognize.initial r) = unionOf (regex true) roots
  next : ∀ start, Fin 128 → Fin (count start) → Nodes (Fin (count false))
  graphEdge : ∀ start b, Path.graphic (char b) → ∀ i,
    image (move g (mask b)) (graph start i) = unionOf (graph false) (next start b i)
  regexEdge : ∀ start b, Path.graphic (char b) → ∀ i,
    image (edge start (char b)) (regex start i) = unionOf (regex false) (next start b i)
  output : ∀ start i, hits (regex start i) (final start true) ↔
    hits (graph start i) (fun q => eps g start true q v)

variable {g : Graph} {v : Usize}

def Basis.simulation (m : Basis g v r) : PatternProof.Simulation g v r where
  related start xs s := ∃ used, xs = unionOf (m.graph start) used ∧
    expand s = unionOf (m.regex start) used
  init := ⟨_,m.initGraph,m.initRegex⟩
  step := by
    rintro start xs s ⟨used,rfl,h⟩ b graphic
    refine ⟨unionOf (m.next start b) used,distributes _ _ _ _ (m.graphEdge start b graphic) used,?_⟩
    rw [step_eq,h]
    exact distributes _ _ _ _ (m.regexEdge start b graphic) used
  eof := by
    rintro start xs s ⟨used,rfl,h⟩
    rw [finish_iff,h,observes]
    change _ ↔ hits _ (fun q => eps g start true q v)
    rw [observes]
    simp only [m.output]

theorem accepts (m : Basis g v r) (p : Path128) (valid : Path.Canonical (bytes p)) :
    (Regex.search r (bytes p)).isSome = true ↔ finalAt g p v :=
  PatternProof.accepts m.simulation p valid

#print axioms finish_iff
#print axioms step_eq
#print axioms accepts
end GateStudy.BasisProof
