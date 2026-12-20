import Emit.LexProof
import Tagged.RenderProof

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.Contract.Literal
open GateStudy.LexProof GateStudy.RenderProof GateStudy.TableText
namespace GateStudy.OperandProof

def slot : Reader Nat := fun xs => do
  let rest ← eat "r[" xs
  untilText "]" rest

theorem slot_ok (j : Nat) (tail : List Char) :
    slot ((register j).toList ++ tail) = some (j,tail) := by
  simp only [slot,register,String.toList_append,List.append_assoc,eat_ok,Option.bind_eq_bind,
    Option.bind_some,until_ok "]" _ _ (by decide)]

def valueAt (eof : Bool) : Reader Source := fun xs => do
  if xs.head? = some '0' then
    let rest ← eat "0" xs
    return (.unset,rest)
  else if xs.head? = some 'r' then
    let (n,rest) ← slot xs
    return (.old n,rest)
  else
    let rest ← eat (if eof then "path.len()+1" else "i") xs
    return (.boundary,rest)

theorem operand_ok (eof : Bool) (x : Source) (tail : List Char) :
    valueAt eof ((operand eof x).toList ++ tail) = some (x,tail) := by
  have zero : ("0".toList ++ tail).head? = some '0' := rfl
  have reg (i : Nat) : ((register i).toList ++ tail).head? = some 'r' := by
    simp only [register,String.toList_append,List.append_assoc];rfl
  have path : ("path.len()+1".toList ++ tail).head? = some 'p' := rfl
  have idx : ("i".toList ++ tail).head? = some 'i' := rfl
  cases x <;> cases eof <;>
    simp only [valueAt,operand,zero,reg,path,idx,Bool.false_eq_true,↓reduceIte,
      show some 'r' ≠ some '0' from by decide,show some 'p' ≠ some '0' from by decide,
      show some 'p' ≠ some 'r' from by decide,show some 'i' ≠ some '0' from by decide,
      show some 'i' ≠ some 'r' from by decide,slot_ok,eat_ok,Option.bind_eq_bind,
      Option.bind_some,pure]

def spansEnd := "])))"

def endpoints : Nat → Reader (List Source)
  | 0, _ => none
  | n+1, xs => do
    if xs.head? = some ']' then
      let tail ← eat spansEnd xs
      return ([],tail)
    let rest ← eat "(" xs
    let (a,rest) ← valueAt true rest
    let rest ← eat "," rest
    let (b,rest) ← valueAt true rest
    let rest ← eat ")," rest
    let (values,tail) ← endpoints n rest
    return (a::b::values,tail)

theorem endpoints_ok (values : List Source) (even : values.length % 2 = 0)
    (fuel : Nat) (bound : (pairs values).length < fuel) (tail : List Char) :
    endpoints fuel ((pairs values).toList ++ (spansEnd.toList ++ tail)) = some (values,tail) := by
  cases fuel with
  | zero => omega
  | succ n =>
    cases values with
    | nil =>
      have hd : (spansEnd.toList ++ tail).head? = some ']' := rfl
      simp only [endpoints,pairs,show "".toList = [] from rfl,List.nil_append,hd,↓reduceIte,
        eat_ok,Option.bind_eq_bind,Option.bind_some,pure]
    | cons a rest =>
      cases rest with
      | nil => simp at even
      | cons b rest =>
        have hd (xs : List Char) : ("(".toList ++ xs).head? ≠ some ']' := by
          change some '(' ≠ some ']'
          decide
        simp only [List.length_cons] at even
        simp only [pairs,String.length_append,show "(".length = 1 from rfl] at bound
        have ih := endpoints_ok rest (by omega) n (by omega) tail
        simp only [endpoints,pairs,String.toList_append,List.append_assoc,hd,↓reduceIte,
          eat_ok,Option.bind_eq_bind,Option.bind_some,operand_ok,ih,pure]
termination_by fuel

def answerStart := "Some((RouteId("
def spanStart := "), Spans::new(&["

def result : Reader (Option Nat × List Source) := fun xs => do
  if xs.head? = some 'N' then
    let tail ← eat "None" xs
    return ((none,[]),tail)
  let rest ← eat answerStart xs
  let (id,rest) ← untilText spanStart rest
  let (values,tail) ← endpoints rest.length rest
  return ((some id,values),tail)

theorem result_ok (winner : Option Nat) (values : List Source)
    (even : values.length % 2 = 0) (absent : winner = none → values = []) (tail : List Char) :
    result ((answer winner values).toList ++ tail) = some ((winner,values),tail) := by
  cases winner with
  | none =>
    have hd : ("None".toList ++ tail).head? = some 'N' := rfl
    simp only [result,answer,hd,↓reduceIte,eat_ok,Option.bind_eq_bind,Option.bind_some,pure,
      absent rfl]
  | some id =>
    have hd (xs : List Char) : (answerStart.toList ++ xs).head? ≠ some 'N' := by
      change some 'S' ≠ some 'N'
      decide
    have lt : (pairs values).length <
        ((pairs values).toList ++ (spansEnd.toList ++ tail)).length := by
      rw [List.length_append,List.length_append]
      change (pairs values).length < (pairs values).length + (4 + tail.length)
      omega
    change result ((answerStart ++ toString id ++ spanStart ++ pairs values ++ spansEnd).toList ++ tail) = _
    simp only [result,String.toList_append,List.append_assoc,hd,↓reduceIte,eat_ok,
      Option.bind_eq_bind,Option.bind_some,until_ok spanStart _ _ (by decide),
      endpoints_ok values even _ lt,pure]

/-- Read the actual result of the extracted finish writer, including
    the distinction between an edge boundary and the path end. -/
theorem emitted (winner : Option U32) (values : Slice moves.Source)
    (even : values.val.length % 2 = 0) (absent : winner = none → values.val = [])
    {text : String} (call : moves.render.finish writer "" winner values = .ok text)
    (tail : List Char) :
    result (text.toList ++ tail) =
      some ((winner.map UScalar.val,values.val.map MovesProof.decode),tail) := by
  rw [RenderProof.finish _ _ _ even] at call
  have eq : text = answer (winner.map UScalar.val) (values.val.map MovesProof.decode) :=
    by simpa using call.symm
  rw [eq]
  exact result_ok _ _ (by simpa using even) (fun h => by simp [absent (by simpa using h)]) tail

end GateStudy.OperandProof
#print axioms GateStudy.OperandProof.operand_ok
#print axioms GateStudy.OperandProof.emitted
