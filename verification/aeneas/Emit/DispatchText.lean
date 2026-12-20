import Emit.AssignProof

open GateStudy.TDFA GateStudy.Contract.Literal GateStudy.RenderProof
open GateStudy.TableText GateStudy.LexProof GateStudy.AssignProof
namespace GateStudy.DispatchText

abbrev Programs := List (Nat × MovesProof.Writes)
abbrev Answer := Option Nat × List TDFA.Source

def beginProgram := "=>{\n"
def endProgram := "}\n"
def beginAnswer := "=>"
def endAnswer := ",\n"

def commands : Programs → String
  | [] => ""
  | (i,ws)::ps => toString i ++ beginProgram ++ statement (tuple ws).1 (tuple ws).2 ++
      endProgram ++ commands ps

def answers : Nat → List Answer → String
  | _, [] => ""
  | i, (winner,vs)::rs =>
    toString i ++ beginAnswer ++ answer winner vs ++ endAnswer ++ answers (i+1) rs

def programs : Nat → Reader Programs
  | 0, _ => none
  | fuel+1, xs => do
    match untilText beginProgram xs with
    | none => return ([],xs)
    | some (i,rest) =>
      let (ws,rest) ← AssignProof.read rest
      let rest ← eat endProgram rest
      let (ps,tail) ← programs fuel rest
      return ((i,ws)::ps,tail)

def results : Nat → Nat → Reader (List Answer)
  | 0, _, _ => none
  | fuel+1, i, xs => do
    match untilText beginAnswer xs with
    | none => return ([],xs)
    | some (j,rest) =>
      if i ≠ j then none else
        let (a,rest) ← OperandProof.result rest
        let rest ← eat endAnswer rest
        let (rs,tail) ← results fuel (i+1) rest
        return (a::rs,tail)

/-- The first newline after the arms belongs to the table template. -/
theorem commands_ok (ps : Programs) (fuel : Nat) (bound : (commands ps).length < fuel)
    (tail : List Char) :
    programs fuel ((commands ps).toList ++ ('\n'::tail)) = some (ps,'\n'::tail) := by
  induction ps generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n =>
      have stop : untilText beginProgram ('\n'::tail) = none := rfl
      simp only [programs,commands,show "".toList = [] from rfl,List.nil_append,stop,pure]
  | cons p ps ih =>
    obtain ⟨k,ws⟩ := p
    cases fuel with
    | zero => omega
    | succ n =>
      have stop (xs : List Char) : (endProgram.toList ++ xs).head? ≠ some '(' := by
        change some '}' ≠ some '('
        decide
      simp only [commands,String.length_append,show endProgram.length = 2 from rfl] at bound
      simp only [programs,commands,String.toList_append,List.append_assoc,
        until_ok beginProgram _ _ (by decide),AssignProof.parse ws _ (stop _),eat_ok,
        Option.bind_eq_bind,Option.bind_some,ih n (by omega),pure]

def Valid (a : Answer) := a.2.length % 2 = 0 ∧ (a.1 = none → a.2 = [])

theorem answers_ok (rs : List Answer) (start fuel : Nat) (valid : ∀ r ∈ rs, Valid r)
    (bound : (answers start rs).length < fuel) (tail : List Char) :
    results fuel start ((answers start rs).toList ++ ('\n'::tail)) = some (rs,'\n'::tail) := by
  induction rs generalizing start fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n =>
      have stop : untilText beginAnswer ('\n'::tail) = none := rfl
      simp only [results,answers,show "".toList = [] from rfl,List.nil_append,stop,pure]
  | cons r rs ih =>
    obtain ⟨w,vs⟩ := r
    obtain ⟨⟨even,absent⟩,rest⟩ := List.forall_mem_cons.mp valid
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [answers,String.length_append,show endAnswer.length = 2 from rfl] at bound
      simp only [results,answers,String.toList_append,List.append_assoc,
        until_ok beginAnswer _ _ (by decide),ne_eq,not_true_eq_false,↓reduceIte,
        OperandProof.result_ok w vs even absent,eat_ok,Option.bind_eq_bind,
        Option.bind_some,ih (start+1) n rest (by omega),pure]

end GateStudy.DispatchText
#print axioms GateStudy.DispatchText.commands_ok
#print axioms GateStudy.DispatchText.answers_ok
