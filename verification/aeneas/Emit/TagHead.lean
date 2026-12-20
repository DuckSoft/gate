import Emit.BranchProof

open GateStudy.Contract.Literal GateStudy.TableText GateStudy.DispatchText
open GateStudy.BranchProof GateStudy.LexProof GateStudy.RenderProof
namespace GateStudy.TagHead

def repeatStart := "loop {\n"
def testStart := "let Some(&b)=path.get(i) else {return "
def testEnd := "}; i+=1; match b {\n"
def go := "state="
def dispatch := "; continue '_dispatch;\n"
def tableStart := "table(path,i,"
def tableEnd := ",&mut r);\n"
def again := "continue;\n"

inductive Token where
  | done (r : Answer)
  | delegate (address : Nat)
  | jump (label : Nat)
  | recur
  | test (loops : Bool) (r : Answer)

def test (loops : Bool) : Reader Token := fun xs => do
  let rest ← eat testStart xs
  let (r,rest) ← OperandProof.result rest
  let tail ← eat testEnd rest
  return (.test loops r,tail)

def read : Reader Token := fun xs => do
  if xs.head? = some 'r' then
    let rest ← eat "return " xs
    if rest.head? = some 't' then
      let (address,tail) ← untilText tableEnd (← eat tableStart rest)
      return (.delegate address,tail)
    else
      let (r,rest) ← OperandProof.result rest
      let tail ← eat ";\n" rest
      return (.done r,tail)
  else if xs.head? = some 's' then
    let (label,tail) ← untilText dispatch (← eat go xs)
    return (.jump label,tail)
  else if xs.head? = some 'c' then
    let tail ← eat again xs
    return (.recur,tail)
  else if xs.take 2 = ['l','o'] then test true (← eat repeatStart xs)
  else test false xs

def spelling : Token → String
  | .done r => "return " ++ answer r.1 r.2 ++ ";\n"
  | .delegate n => "return " ++ tableStart ++ toString n ++ tableEnd
  | .jump n => go ++ toString n ++ dispatch
  | .recur => again
  | .test loops r => (if loops then repeatStart else "") ++ testStart ++
      answer r.1 r.2 ++ testEnd

def Correct : Token → Prop
  | .done r | .test _ r => Valid r
  | _ => True

theorem noParen (tok : Token) (tail : List Char) :
    ((spelling tok).toList ++ tail).head? ≠ some '(' := by
  cases tok with
  | test loops r =>
    cases loops <;> simp only [spelling,Bool.false_eq_true,↓reduceIte,String.toList_append,
      String.empty_append,List.append_assoc] <;> change some 'l' ≠ some '(' <;> decide
  | done | delegate =>
    simp only [spelling,String.toList_append,List.append_assoc]
    change some 'r' ≠ some '('
    decide
  | jump =>
    simp only [spelling,String.toList_append,List.append_assoc]
    change some 's' ≠ some '('
    decide
  | recur => change some 'c' ≠ some '('; decide

theorem positive (tok : Token) : 0 < (spelling tok).length := by
  cases tok <;> simp only [spelling,String.length_append,show go.length = 6 from rfl,
    show again.length = 10 from rfl,show "return ".length = 7 from rfl,
    show testStart.length = 38 from rfl] <;> omega

theorem roundtrip (tok : Token) (valid : Correct tok) (tail : List Char) :
    read ((spelling tok).toList ++ tail) = some (tok,tail) := by
  have r (cs : List Char) : ("return ".toList ++ cs).head? = some 'r' := rfl
  have s (cs : List Char) : (go.toList ++ cs).head? = some 's' := rfl
  have c (cs : List Char) : (again.toList ++ cs).head? = some 'c' := rfl
  have t (cs : List Char) : (tableStart.toList ++ cs).head? = some 't' := rfl
  have last (w : Option Nat) (vs : List TDFA.Source) (cs : List Char) :
      ((answer w vs).toList ++ cs).head? ≠ some 't' := by
    cases w with
    | none => simp only [answer]; change some 'N' ≠ some 't';decide
    | some =>
      simp only [answer,String.toList_append,List.append_assoc]
      change some 'S' ≠ some 't'
      decide
  have l (cs : List Char) : (testStart.toList ++ cs).head? = some 'l' := rfl
  have o (cs : List Char) : (repeatStart.toList ++ cs).head? = some 'l' := rfl
  have lo (cs : List Char) : (repeatStart.toList ++ cs).take 2 = ['l','o'] := rfl
  have le (cs : List Char) : (testStart.toList ++ cs).take 2 ≠ ['l','o'] := by
    change ['l','e'] ≠ ['l','o']
    decide
  cases tok with
  | done ans =>
    simp only [read,spelling,String.toList_append,List.append_assoc,r,last,↓reduceIte,
      eat_ok,Option.bind_eq_bind,Option.bind_some,
      OperandProof.result_ok _ _ valid.1 valid.2,pure]
  | delegate n =>
    simp only [read,spelling,String.toList_append,List.append_assoc,r,t,↓reduceIte,
      eat_ok,Option.bind_eq_bind,Option.bind_some,until_ok tableEnd _ _ (by decide),pure]
  | jump n =>
    simp only [read,spelling,String.toList_append,List.append_assoc,s,↓reduceIte,
      show some 's' ≠ some 'r' from by decide,eat_ok,Option.bind_eq_bind,
      Option.bind_some,until_ok dispatch _ _ (by decide),pure]
  | recur =>
    simp only [read,spelling,c,↓reduceIte,show some 'c' ≠ some 'r' from by decide,
      show some 'c' ≠ some 's' from by decide,eat_ok,Option.bind_eq_bind,Option.bind_some,pure]
  | test loops ans =>
    cases loops <;>
      simp only [read,spelling,Bool.false_eq_true,↓reduceIte,String.empty_append,
        String.toList_append,List.append_assoc,l,o,lo,le,
        show some 'l' ≠ some 'r' from by decide,show some 'l' ≠ some 's' from by decide,
        show some 'l' ≠ some 'c' from by decide,eat_ok,Option.bind_eq_bind,
        Option.bind_some,test,OperandProof.result_ok _ _ valid.1 valid.2,pure]

end GateStudy.TagHead
#print axioms GateStudy.TagHead.roundtrip
