import Emit.OperandProof

open Aeneas Aeneas.Std Aeneas.Std.WP GateStudy.TDFA GateStudy.Contract.Literal
open GateStudy.OperandProof GateStudy.RenderProof GateStudy.TableText
namespace GateStudy.AssignProof

def lhs : MovesProof.Writes → String
  | [] => ""
  | (j,_) :: rest => register j ++ "," ++ lhs rest

def rhs : MovesProof.Writes → String
  | [] => ""
  | (_,x) :: rest => operand false x ++ "," ++ rhs rest

theorem form (ws : MovesProof.Writes) : tuple ws = (lhs ws,rhs ws) := by
  have aux (l r : String) :
      ws.foldl (fun out p => (out.1 ++ register p.1 ++ ",",out.2 ++ operand false p.2 ++ ","))
        (l,r) = (l ++ lhs ws,r ++ rhs ws) := by
    induction ws generalizing l r with
    | nil => simp [lhs,rhs]
    | cons p ps ih =>
      rw [List.foldl_cons,ih]
      simp only [lhs,rhs,String.append_assoc]
  simpa [tuple] using aux "" ""

def middle := ")=("
def closing := ");\n"

def slots : Nat → Reader (List Nat)
  | 0, _ => none
  | fuel+1, xs => do
    if xs.head? = some ')' then
      let tail ← eat middle xs
      return ([],tail)
    let (j,rest) ← slot xs
    let rest ← eat "," rest
    let (js,tail) ← slots fuel rest
    return (j::js,tail)

def operands : List Nat → Reader MovesProof.Writes
  | [], xs => do
    let tail ← eat closing xs
    return ([],tail)
  | j::js, xs => do
    let (x,rest) ← valueAt false xs
    let rest ← eat "," rest
    let (rest,tail) ← operands js rest
    return ((j,x)::rest,tail)

theorem slots_ok (ws : MovesProof.Writes) (fuel : Nat) (bound : (lhs ws).length < fuel)
    (tail : List Char) :
    slots fuel ((lhs ws).toList ++ (middle.toList ++ tail)) = some (ws.map Prod.fst,tail) := by
  induction ws generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n =>
      have hd : (middle.toList ++ tail).head? = some ')' := rfl
      simp only [slots,lhs,show "".toList = [] from rfl,List.nil_append,hd,↓reduceIte,
        eat_ok,Option.bind_eq_bind,Option.bind_some,pure,List.map_nil]
  | cons p ps ih =>
    obtain ⟨j,x⟩ := p
    cases fuel with
    | zero => omega
    | succ n =>
      have hd (xs : List Char) : ((register j).toList ++ xs).head? ≠ some ')' := by
        simp only [register,String.toList_append,List.append_assoc]
        change some 'r' ≠ some ')'
        decide
      simp only [lhs,String.length_append,show ",".length = 1 from rfl] at bound
      simp only [slots,lhs,String.toList_append,List.append_assoc,hd,↓reduceIte,slot_ok,eat_ok,
        Option.bind_eq_bind,Option.bind_some,ih n (by omega),pure,List.map_cons]

theorem operands_ok (ws : MovesProof.Writes) (tail : List Char) :
    operands (ws.map Prod.fst) ((rhs ws).toList ++ (closing.toList ++ tail)) = some (ws,tail) := by
  induction ws with
  | nil =>
    simp only [operands,rhs,show "".toList = [] from rfl,List.nil_append,eat_ok,
      Option.bind_eq_bind,Option.bind_some,pure,List.map_nil]
  | cons p ps ih =>
    obtain ⟨j,x⟩ := p
    simp only [operands,rhs,String.toList_append,List.append_assoc,List.map_cons,operand_ok,
      eat_ok,Option.bind_eq_bind,Option.bind_some,ih,pure]

def statement (l r : String) :=
  if l.isEmpty then "" else "(" ++ l ++ middle ++ r ++ closing

def read : Reader MovesProof.Writes := fun xs => do
  if xs.head? = some '(' then
    let rest ← eat "(" xs
    let (js,rest) ← slots rest.length rest
    operands js rest
  else return ([],xs)

theorem parse (ws : MovesProof.Writes) (tail : List Char) (stop : tail.head? ≠ some '(') :
    read ((statement (tuple ws).1 (tuple ws).2).toList ++ tail) = some (ws,tail) := by
  rw [form]
  by_cases nil : ws = []
  · subst ws
    simp only [statement,lhs,show "".isEmpty = true from rfl,↓reduceIte,
      show "".toList = [] from rfl,List.nil_append,read,stop,pure]
  have nonempty : (lhs ws).isEmpty = false := by
    cases ws with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨j,x⟩ := p
      simp [lhs,register]
  have hd (xs : List Char) : ("(".toList ++ xs).head? = some '(' := rfl
  have lt (more : List Char) :
      (lhs ws).length < ((lhs ws).toList ++ (middle.toList ++ more)).length := by
    rw [List.length_append,List.length_append]
    change (lhs ws).length < (lhs ws).length + (3 + more.length)
    omega
  simp only [read,statement,nonempty,Bool.false_eq_true,↓reduceIte,String.toList_append,
    List.append_assoc,hd,eat_ok,Option.bind_eq_bind,Option.bind_some,
    slots_ok ws _ (lt _) _,operands_ok]

theorem executed (op : Slice moves.Source) {l r : String}
    (call : moves.lower sink op ("","") = .ok (l,r))
    (tail : List Char) (stop : tail.head? ≠ some '(') :
    ∃ ws, read ((statement l r).toList ++ tail) = some (ws,tail) ∧
      ws.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ a ∈ ws, a.1 < op.val.length) ∧
      ∀ (target pos : Nat) (bank : Bank),
        MovesProof.execute ws bank pos =
          TDFA.transfer ⟨target,op.val.map MovesProof.decode⟩ bank pos := by
  have proof := rendered_transfer op
  rw [call,spec_ok] at proof
  obtain ⟨ws,text,correct⟩ := proof
  refine ⟨ws,?_,correct⟩
  have parsed := parse ws tail stop
  rw [← text] at parsed
  exact parsed

end GateStudy.AssignProof
#print axioms GateStudy.AssignProof.executed
