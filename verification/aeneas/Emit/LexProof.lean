import Emit.PieceProof

open GateStudy.Contract.Literal GateStudy.TableText GateStudy.PieceProof
namespace GateStudy.LexProof

def untilText (suffix : String) : Reader Nat := fun input => do
  let (n,rest) ← number 10 input
  let tail ← eat suffix rest
  return (n,tail)

theorem until_ok (suffix : String) (n : Nat) (tail : List Char)
    (stop : suffix.toList.head?.map (digit 10) = some false) :
    untilText suffix ((toString n).toList ++ (suffix.toList ++ tail)) = some (n,tail) := by
  have h : number 10 ((toString n).toList ++ (suffix.toList ++ tail)) =
      some (n,suffix.toList ++ tail) := by
    cases eq : suffix.toList with
    | nil => simp [eq] at stop
    | cons c cs => exact decimal n c (cs ++ tail) (by simpa [eq] using stop)
  simp only [untilText,h,Option.bind_eq_bind,Option.bind_some,eat_ok,pure]

def resultId : Reader (Option Nat) := fun xs => do
  if xs.head? = some 'N' then
    let tail ← eat "None" xs
    return (none,tail)
  else
    let rest ← eat "Some(RouteId(" xs
    let (n,tail) ← untilText "))" rest
    return (some n,tail)

theorem result_ok (winner : Option Nat) (tail : List Char) :
    resultId ((answerText winner).toList ++ tail) = some (winner,tail) := by
  cases winner with
  | none =>
    have h : ("None".toList ++ tail).head? = some 'N' := rfl
    simp only [resultId,answerText,h,↓reduceIte,eat_ok,Option.bind_eq_bind,Option.bind_some,pure]
  | some i =>
    have h (cs : List Char) : ("Some(RouteId(".toList ++ cs).head? ≠ some 'N' := by
      change some 'S' ≠ some 'N'
      decide
    simp only [resultId,answerText,String.toList_append,List.append_assoc,h,↓reduceIte,
      eat_ok,Option.bind_eq_bind,Option.bind_some,until_ok "))" _ _ (by decide),pure]

inductive Head where
  | done (answer : Option Nat)
  | table (offset : Nat)
  | jump (id : Nat)
  | branch (answer : Option Nat)

def readHead : Reader Head := fun xs => do
  match xs.head? with
  | some 's' =>
    let rest ← eat "state = " xs
    let (id,tail) ← untilText again rest
    return (.jump id,tail)
  | some 'l' =>
    let rest ← eat PieceProof.branch xs
    let (id,rest) ← resultId rest
    let tail ← eat afterAnswer rest
    return (.branch id,tail)
  | _ =>
    let rest ← eat "return " xs
    if rest.head? = some 't' then
      let rest ← eat "table(bytes.as_slice(), " rest
      let (offset,tail) ← untilText ");\n" rest
      return (.table offset,tail)
    else
      let (id,rest) ← resultId rest
      let tail ← eat ";\n" rest
      return (.done id,tail)

def spell : Head → String
  | .jump i => "state = " ++ toString i ++ again
  | .table i => delegate ++ toString i ++ ");\n"
  | .branch w => branch ++ answerText w ++ afterAnswer
  | .done w => "return " ++ answerText w ++ ";\n"

theorem head_ok (h : Head) (tail : List Char) :
    readHead ((spell h).toList ++ tail) = some (h,tail) := by
  have r (cs : List Char) : ("return ".toList ++ cs).head? = some 'r' := rfl
  have t (cs : List Char) : ("table(bytes.as_slice(), ".toList ++ cs).head? = some 't' := rfl
  have s (cs : List Char) : ("state = ".toList ++ cs).head? = some 's' := rfl
  have l (cs : List Char) : (branch.toList ++ cs).head? = some 'l' := rfl
  have a (w : Option Nat) (cs : List Char) :
      ((answerText w).toList ++ cs).head? ≠ some 't' := by
    cases w with
    | none => change some 'N' ≠ some 't'; decide
    | some => simp only [answerText,String.toList_append,List.append_assoc]; change some 'S' ≠ some 't'; decide
  cases h <;> simp only [spell,readHead,show delegate = "return " ++ "table(bytes.as_slice(), " from rfl,
    String.toList_append,List.append_assoc,s,r,l,t,a,↓reduceIte,eat_ok,Option.bind_eq_bind,Option.bind_some,
    until_ok again _ _ (by decide),until_ok ");\n" _ _ (by decide),result_ok,pure] <;> rfl

def tag (fuel : Nat) : Reader (Option (List Nat)) := fun xs => do
  match RangeProof.read fuel xs with
  | some (keys,rest) =>
    let tail ← eat arrow rest
    return (some keys,tail)
  | none =>
    let tail ← eat defaultArm xs
    return (none,tail)

theorem keys_ok (ps : List RangeProof.Piece) (valid : ∀ p ∈ ps, RangeProof.ends p)
    (ne : ps ≠ []) (fuel : Nat) (size : ps.length ≤ fuel) (tail : List Char) :
    tag fuel ((RangeProof.spell ps).toList ++ (arrow.toList ++ tail)) =
      some (some (ps.flatMap RangeProof.interval),tail) := by
  have h : RangeProof.read fuel ((RangeProof.spell ps).toList ++ (arrow.toList ++ tail)) =
      some (ps.flatMap RangeProof.interval,arrow.toList ++ tail) :=
    RangeProof.parse ps valid ne fuel size ' ' ("=> {\n".toList ++ tail) (Or.inl rfl)
  simp only [tag,h,eat_ok,Option.bind_eq_bind,Option.bind_some,pure]

theorem fallback_ok (fuel : Nat) (tail : List Char) :
    tag fuel (defaultArm.toList ++ tail) = some (none,tail) := by
  have h : RangeProof.read fuel (defaultArm.toList ++ tail) = none := by
    cases fuel with
    | zero => rfl
    | succ n =>
      have e : RangeProof.readOne (defaultArm.toList ++ tail) = none := rfl
      simp [RangeProof.read,e]
  simp only [tag,h,eat_ok,Option.bind_eq_bind,Option.bind_some,pure]

end GateStudy.LexProof
#print axioms GateStudy.LexProof.head_ok
#print axioms GateStudy.LexProof.keys_ok
#print axioms GateStudy.LexProof.fallback_ok
