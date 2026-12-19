import TDFA.Stack
import TDFA.Recognize

open GateStudy.TDFA GateStudy.Spec GateStudy.TDFA.Ordered
open GateStudy.TDFA.Recognize (Accept Eps Move)

namespace GateStudy.TDFA.Anchor

/-- A noninitial restart cannot accept at EOF or advance on any byte.
    These are properties of the numbered graph before tag selection. -/
def Anchored (r : Regex.Program) :=
  ¬ Accept r false true r.entry ∧ ∀ b d, ¬ Move r false r.entry b d

variable {r : Regex.Program} {w : Nat} {q d : PC r} {stop : Bool}

theorem ending (path : Eps r false stop q d) : Eps r false true q d := by
  induction path with
  | refl => exact .refl
  | fork op side _ ih => exact .fork op side ih
  | save op _ ih => exact .save op ih
  | beginPath _ bad => contradiction
  | endPath op _ _ ih => exact .endPath op rfl ih

private theorem extend {u : PC r} (path : Eps r false stop q d) (next : Eps r false stop d u) :
    Eps r false stop q u := by
  induction path with
  | refl => exact next
  | fork op side _ ih => exact .fork op side (ih next)
  | save op _ ih => exact .save op (ih next)
  | beginPath _ bad => contradiction
  | endPath op e _ ih => exact .endPath op e (ih next)

theorem silent (h : Anchored r) (slots : Fin w → Nat) (look : Option UInt8) :
    Stack.Silent (selected r slots Source.boundary false look) r.entry := by
  refine ⟨Eps r false look.isNone r.entry,.refl,?_⟩
  intro i path
  unfold selected
  cases op : r.code i with
  | fail => trivial
  | accept => exact (h.1 ⟨i,ending path,op⟩).elim
  | save => exact extend path (.save op .refl)
  | fork => exact ⟨extend path (.fork op (.inl rfl) .refl),extend path (.fork op (.inr rfl) .refl)⟩
  | beginPath => trivial
  | endPath =>
    cases look with
    | some => trivial
    | none => exact extend path (.endPath op rfl .refl)
  | byte lo hi j =>
    cases look with
    | none => trivial
    | some b =>
      by_cases hit : lo ≤ b ∧ b ≤ hi
      · exact (h.2 b j ⟨i,lo,hi,path,op,hit⟩).elim
      · simp [hit]


theorem exact_condition (slots : Fin w → Nat) :
    (∀ look, Stack.Silent (selected r slots Source.boundary false look) r.entry) ↔ Anchored r := by
  refine ⟨?_,fun h => silent h slots⟩
  intro quiet
  have dead (look : Option UInt8) (i : PC r) (path : Eps r false look.isNone r.entry i) :
      Stack.Silent (selected r slots Source.boundary false look) i := by
    obtain ⟨set,root,closed⟩ := quiet look
    refine ⟨set,?_,closed⟩
    generalize r.entry = q at path root
    induction path with
    | refl => exact root
    | fork op side _ ih =>
      have both := closed _ root
      simp [selected,op] at both
      apply ih
      rcases side with rfl | rfl
      · exact both.1
      · exact both.2
    | save op _ ih =>
      apply ih
      simpa [selected,op] using closed _ root
    | beginPath _ bad => contradiction
    | endPath op stop _ ih =>
      apply ih
      simpa [selected,op,stop] using closed _ root
  constructor
  · rintro ⟨i,path,op⟩
    obtain ⟨set,mem,h⟩ := dead none i path
    simpa [selected,op] using h i mem
  · rintro b d ⟨i,lo,hi,path,op,test⟩
    obtain ⟨set,mem,h⟩ := dead (some b) i path
    simpa [selected,op,test] using h i mem

end GateStudy.TDFA.Anchor
