import WalkLink
import TDFA.Layout

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.TDFA.Ordered GateStudy.Spec

namespace GateStudy.WalkProgram

variable {r : Regex.Program} {w : Nat} {slots : Fin w → Nat}

abbrev Table (r : Regex.Program) := UInt8 → Option (PC r)

/-- Sparse transitions and dense rows both denote partial functions.
    A private fork combines two disjoint sets of bytes. -/
inductive Ranges (r : Regex.Program) : PC r → List (PC r) → Table r → Prop where
  | range {q lo hi i} (op : r.code q = .byte lo hi i) :
      Ranges r q [] (fun b => if lo ≤ b ∧ b ≤ hi then some i else none)
  | fork {q a b xs ys l m} (op : r.code q = .fork a b)
      (left : Ranges r a xs l) (right : Ranges r b ys m)
      (separate : ∀ u, l u = none ∨ m u = none) :
      Ranges r q ((a::xs) ++ (b::ys)) (fun u => (l u).or (m u))

theorem Ranges.resolve {q aux t} (rs : Ranges r q aux t) (slots : Fin w → Nat)
    (start : Bool) (look : Option UInt8) :
    WalkBytes.Tree (selected r slots Source.boundary start look) q aux (look.bind t) := by
  induction rs with
  | range op =>
    rename_i q lo hi i
    cases look with
    | none => exact .miss (by simp [selected,op])
    | some x =>
      by_cases yes : lo ≤ x ∧ x ≤ hi
      · simp only [Option.bind_some,yes]
        exact .hit (by simp [selected,op,yes])
      · simp only [Option.bind_some,yes,↓reduceIte]
        exact .miss (by simp [selected,op,yes])
  | fork op _ _ separate ihL ihR =>
    cases look with
    | none => exact .fork (by simp [selected,op]) ihL ihR (.inl rfl)
    | some x => exact .fork (by simp [selected,op]) ihL ihR (separate x)

/-- A capture slot maps to exactly its requested endpoint index.
    Unrequested slots leave every register untouched. -/
structure Slots (slots : Fin w → Nat) where
  index : Nat → Option Usize
  exactIndex : ∀ slot k, (index slot).map UScalar.val = some k.val ↔ slots k = slot
  bound : ∀ slot j, index slot = some j → j.val < w

def mark (slots : Fin w → Nat) (slot : Nat) (t : Sources w) : Sources w :=
  fun k => if slots k = slot then Source.boundary else t k

theorem Slots.write (s : Slots slots) {slot : Nat} {j : Usize}
    (found : s.index slot = some j) (t : Sources w) :
    List.ofFn (mark slots slot t) = (List.ofFn t).set j.val Source.boundary := by
  apply List.ext_getElem (by simp)
  intro k hk _
  have atK := s.exactIndex slot ⟨k,by simpa using hk⟩
  rw [found] at atK
  simp only [Option.map_some,Option.some.injEq] at atK
  simp [mark,List.getElem_set,← atK,eq_comm]

theorem Slots.ignored (s : Slots slots) {slot : Nat} (absent : s.index slot = none) :
    mark slots slot = id := by
  funext t k
  have no : slots k ≠ slot := fun eq => by
    have := (s.exactIndex slot k).mpr eq
    simp [absent] at this
  simp [mark,no]


inductive State (r : Regex.Program) where
  | fail
  | accept
  | beginPath (next : PC r)
  | endPath (next : PC r)
  | capture (slot : Nat) (next : PC r)
  | split (a b : PC r)
  | union (alts : Slice (PC r))
  | bytes (table : Table r)

def resolve (s : Slots slots) (start : Bool) (look : Option UInt8) :
    State r → walk.Action (PC r)
  | .fail => .Skip
  | .accept => .Accept
  | .beginPath i => if start then .Jump i else .Skip
  | .endPath i => if look.isNone then .Jump i else .Skip
  | .capture slot i => match s.index slot with
    | none => .Jump i
    | some j => .Write i j
  | .split a b => .Split a b
  | .union alts => .Union alts
  | .bytes t => match look.bind t with
    | none => .Skip
    | some i => .Consume i

def Layout (owner : PC r → PC r) (slots : Fin w → Nat) (q : PC r) : State r → Prop
  | .fail => r.code q = .fail
  | .accept => r.code q = .accept
  | .beginPath i => owner i = i ∧ r.code q = .beginPath i
  | .endPath i => owner i = i ∧ r.code q = .endPath i
  | .capture slot i => owner i = i ∧ r.code q = .save slot i
  | .split a b => owner a = a ∧ owner b = b ∧ r.code q = .fork a b
  | .union alts => (∀ i ∈ alts.val, owner i = i) ∧ ∃ aux,
      (∀ start look, WalkFan.Fan (selected r slots Source.boundary start look) q aux alts.val) ∧
      (∀ i ∈ aux, owner i = q) ∧ (q::aux).Nodup
  | .bytes t => (∀ b i, t b = some i → owner i = i) ∧ ∃ aux,
      Ranges r q aux t ∧ (∀ i ∈ aux, owner i = q) ∧ (q::aux).Nodup

private theorem skip {I B : Type} {dst : I → Op I B} {q : I} (owner : I → I)
    (h : dst q = .fail) : WalkBytes.Lookup owner dst q none :=
  ⟨[],.miss h,by simp,by simp⟩

theorem instruction {owner : PC r → PC r} {q : PC r} {state : State r}
    (s : Slots slots) (start : Bool) (look : Option UInt8) (layout : Layout owner slots q state) :
    WalkLink.Instruction owner (selected r slots Source.boundary start look)
      List.ofFn Source.boundary q (resolve s start look state) := by
  cases state <;> simp only [Layout] at layout
  case fail => exact skip owner (by simp [selected,layout])
  case accept => simp [resolve,WalkLink.Instruction,selected,layout]
  case split => exact ⟨layout.1,layout.2.1,by simp [selected,layout.2.2]⟩
  case beginPath =>
    cases start
    · exact skip owner (by simp [selected,layout.2])
    · exact ⟨layout.1,by simp [selected,layout.2]⟩
  case endPath =>
    cases look
    · exact ⟨layout.1,by simp [selected,layout.2]⟩
    · exact skip owner (by simp [selected,layout.2])
  case capture slot i =>
    have save : selected r slots Source.boundary start look q = .jump i (mark slots slot) := by
      simp only [selected,layout.2]; rfl
    rw [resolve]
    cases found : s.index slot with
    | none => exact ⟨layout.1,by rw [save,s.ignored found]⟩
    | some j => exact ⟨layout.1,_,save,s.write found⟩
  case union =>
    obtain ⟨real,aux,fan,priv,unique⟩ := layout
    exact ⟨real,aux,fan start look,priv,unique⟩
  case bytes t =>
    obtain ⟨real,aux,rs,priv,unique⟩ := layout
    have tree := rs.resolve slots start look
    rw [resolve]
    cases found : look.bind t with
    | none => rw [found] at tree; exact ⟨aux,tree,priv,unique⟩
    | some i =>
      rw [found] at tree
      refine ⟨?_,aux,tree,priv,unique⟩
      cases look with
      | none => contradiction
      | some x => exact real x i found

/-- One numbered graph and one slot map for all positions and lookaheads. -/
structure Tracker (r : Regex.Program) {w : Nat} (slots : Fin w → Nat) where
  owner : PC r → PC r
  state : PC r → State r
  columns : Slots slots
  entry : owner r.entry = r.entry
  layout : ∀ q, owner q = q → Layout owner slots q (state q)

def Tracker.code (tracker : Tracker r slots) (start : Bool) (look : Option UInt8)
    (q : PC r) := resolve tracker.columns start look (tracker.state q)

theorem Tracker.local_step (tracker : Tracker r slots) (start : Bool) (look : Option UInt8)
    (q : PC r) (root : tracker.owner q = q) :
    WalkLink.Instruction tracker.owner (selected r slots Source.boundary start look)
      List.ofFn Source.boundary q (tracker.code start look q) :=
  instruction tracker.columns start look (tracker.layout q root)

#print axioms GateStudy.WalkProgram.Tracker.local_step
end GateStudy.WalkProgram
