import Emit.SourceProof

open Aeneas Aeneas.Std GateStudy.ModuleProof GateStudy.EmitterProof
open GateStudy.Contract.Literal GateStudy.TableText
namespace GateStudy.PieceProof
open selectors.native

def answerText : Option Nat → String
  | none => "None"
  | some i => "Some(RouteId(" ++ toString i ++ "))"

theorem answer (s : String) (id : Option U32) :
    selectors.native.answer buffer s id = .ok (s ++ answerText (id.map UScalar.val)) := by
  cases id with
  | none => simp [selectors.native.answer,buffer,decode_toStr,answerText]
  | some i =>
    have cast : (UScalar.cast .Usize i).val = i.val := by scalar_tac
    simp [selectors.native.answer,buffer,decode_toStr,answerText,lift,cast,String.append_assoc]

def openLoop := "let mut bytes = path.iter(); let mut state = 0usize;\nloop { match state {\n"
def closeLoop := "_ => unreachable!(),\n} }\n"
def arrow := " => {\n"
def defaultArm := "_ => {\n"
def close := "}\n"
def endBranch := "}\n}\n"
def branch := "let Some(&byte) = bytes.next() else { return "
def afterAnswer := "; }; match byte {\n"
def delegate := "return table(bytes.as_slice(), "
def again := "; continue;\n"

def literal : Fragment → String
  | .Start => openLoop
  | .Label n => toString n.val ++ arrow
  | .Branch r => branch ++ answerText (r.map UScalar.val) ++ afterAnswer
  | .Arm _ => ""
  | .Default => defaultArm
  | .Return r => "return " ++ answerText (r.map UScalar.val) ++ ";\n"
  | .Delegate i => delegate ++ toString i.val ++ ");\n"
  | .Jump n => "state = " ++ toString n.val ++ again
  | .Close => close
  | .EndBranch => endBranch
  | .Finish => closeLoop

theorem fixed (s : String) (f : Fragment) (notArm : ∀ ks, f ≠ .Arm ks) :
    write buffer s f = .ok (s ++ literal f) := by
  have txt (p : String) (v : Str) : buffer.text p v = .ok (p ++ decode v) := rfl
  have num (p : String) (i : Usize) : buffer.decimal p i = .ok (p ++ toString i.val) := rfl
  cases f
  case Arm ks => exact False.elim (notArm ks rfl)
  all_goals
    simp only [write,answer,txt,num,bind_ok,decode_toStr]
    simp [literal,openLoop,closeLoop,arrow,
      defaultArm,close,endBranch,branch,afterAnswer,delegate,again,String.append_assoc]

theorem arm (s : String) (keys : Slice Usize) (ne : keys.val ≠ [])
    (bounded : ∀ b ∈ keys.val, b.val < Usize.max) :
    ∃ ps, write buffer s (.Arm keys) = .ok (s ++ RangeProof.spell ps ++ arrow) ∧
      ps ≠ [] ∧ (∀ p ∈ ps, RangeProof.ends p) ∧
      ps.flatMap RangeProof.interval = keys.val.map UScalar.val := by
  obtain ⟨ps,run,well,_,eq⟩ := RangeProof.ranges_correct keys s bounded
  refine ⟨ps,?_,by intro e; simp [e,ne] at eq,well,eq⟩
  rw [write,run,bind_ok]
  simp [buffer,decode_toStr,arrow]

end GateStudy.PieceProof
#print axioms GateStudy.PieceProof.fixed
#print axioms GateStudy.PieceProof.arm
