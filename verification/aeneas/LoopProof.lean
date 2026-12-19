import TreeProof

open Aeneas Aeneas.Std GateStudy.Contract.Literal GateStudy.ModuleProof
open GateStudy.TableText GateStudy.SourceProof GateStudy.PieceProof GateStudy.LexProof
open GateStudy.TreeProof
namespace GateStudy.LoopProof

abbrev Blocks := List (Nat × Body)

def entries : Nat → Reader Blocks
  | 0, _ => none
  | fuel+1, xs => do
    match untilText arrow xs with
    | none =>
      let tail ← eat closeLoop xs
      return ([],tail)
    | some (id,next) =>
      let (body,last) ← readBody fuel next
      let more ← eat close last
      let (rest,tail) ← entries fuel more
      return ((id,body)::rest,tail)

inductive Calls : String → Blocks → String → Prop where
  | finish {s out} (call : Writes s .Finish out) : Calls s [] out
  | label {s next last more out i body rest} (start : Writes s (.Label i) next)
      (action : Block next body last) (stop : Writes last .Close more)
      (later : Calls more rest out) : Calls s ((i.val,body)::rest) out

variable {s out : String} {blocks : Blocks}

theorem parsed (h : Calls s blocks out) : Consumed entries s blocks out := by
  induction h with
  | @finish s out call =>
    refine ⟨closeLoop,output call (by simp),?_⟩
    intro fuel bound tail
    have : closeLoop.length > 0 := by decide
    cases fuel with
    | zero => omega
    | succ n =>
      have no : untilText arrow (closeLoop.toList ++ tail) = none := rfl
      simp only [entries,no,eat_ok,Option.bind_eq_bind,Option.bind_some,pure]
  | @label s next last more out i body rest start action stop later ih =>
    obtain ⟨x,ex,px⟩ := TreeProof.parsed action
    obtain ⟨y,ey,py⟩ := ih
    refine ⟨toString i.val ++ arrow ++ x ++ close ++ y,?_,?_⟩
    · rw [ey,output stop (by simp),ex,output start (by simp)]
      simp only [PieceProof.literal,String.append_assoc]
    intro fuel bound tail
    simp only [String.length_append,show arrow.length = 6 from rfl] at bound
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [String.toList_append,List.append_assoc,entries,until_ok arrow _ _ (by decide),
        Option.bind_eq_bind,Option.bind_some,px n (by omega),eat_ok,py n (by omega),pure]

def closing := " }\nplain(path).map(|id| (id,Spans::new(&[])))"

def parseLoop (t : Option Table) (xs : List Char) : Option Source := do
  let rest ← eat openLoop xs
  let (blocks,tail) ← entries rest.length rest
  if tail = closing.toList then some ⟨t,blocks,.jump 0⟩ else none

theorem recover {next} (start : Writes s .Start next) (calls : Calls next blocks out)
    (t : Option Table) :
    ∃ text : String, out = s ++ text ∧ text.toList.head? = some 'l' ∧
      parseLoop t (text.toList ++ closing.toList) = some ⟨t,blocks,.jump 0⟩ := by
  obtain ⟨body,eq,parse⟩ := parsed calls
  refine ⟨openLoop ++ body,?_,?_,?_⟩
  · rw [eq,output start (by simp),String.append_assoc]; rfl
  · rw [String.toList_append]; rfl
  · have size : body.length ≤ (body.toList ++ closing.toList).length := by rw [List.length_append]; exact Nat.le_add_right _ _
    simp only [parseLoop,String.toList_append,List.append_assoc,eat_ok,Option.bind_eq_bind,
      Option.bind_some,parse _ size,↓reduceIte]

end GateStudy.LoopProof
#print axioms GateStudy.LoopProof.recover
