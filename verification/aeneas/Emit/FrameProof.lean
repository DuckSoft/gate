import Emit.TagText
import Emit.GraphProof

open Aeneas Aeneas.Std GateStudy.RenderProof GateStudy.DispatchText
open GateStudy.BranchProof GateStudy.TagHead GateStudy.TagTree
namespace GateStudy.FrameProof

def decoded (r : moves.graph.Finish) : Answer :=
  (r.winner.map UScalar.val,(alloc.vec.Vec.deref r.values).val.map MovesProof.decode)

def syntaxOf : moves.native.TaggedFragment → String
  | .Bank size => TagText.bank ++ toString size.val ++ TagText.bankEnd
  | .Direct addr => TagText.direct ++ toString addr.val ++ ",&mut r)"
  | .Start => TagText.dispatch
  | .Label id => toString id.val ++ beginProgram
  | .Return r => spelling (.done (decoded r))
  | .Test loops r => spelling (.test loops (decoded r))
  | .Default => fallback
  | .Arm => beginProgram
  | .Again => spelling .recur
  | .Delegate addr => spelling (.delegate addr.val)
  | .Jump id => spelling (.jump id.val)
  | .Close => close
  | .End => TagText.finish

def Legal : moves.native.TaggedFragment → Prop
  | .Return r | .Test _ r => Valid (decoded r)
  | _ => True

theorem emitted (src : String) (fragment : moves.native.TaggedFragment) (ok : Legal fragment) :
    moves.native.write writer src fragment = .ok (src ++ syntaxOf fragment) := by
  have text (s : String) (v : Str) : writer.text s v = .ok (s ++ EmitterProof.decode v) := rfl
  have num (s : String) (v : Usize) : writer.decimal s v = .ok (s ++ toString v.val) := rfl
  cases fragment with
  | Return r =>
    have even := ok.1
    simp only [decoded,List.length_map] at even
    simp only [moves.native.write,text,EmitterProof.decode_toStr,bind_ok,finish _ _ _ even,syntaxOf,spelling,decoded,
      String.append_assoc]
  | Test loops r =>
    have even := ok.1
    simp only [decoded,List.length_map] at even
    cases loops <;>
      simp only [moves.native.write,text,EmitterProof.decode_toStr,bind_ok,finish _ _ _ even,syntaxOf,spelling,decoded,
        Bool.false_eq_true,↓reduceIte,String.append_assoc,String.empty_append] <;> rfl
  | _ =>
    simp only [moves.native.write,text,num,EmitterProof.decode_toStr,bind_ok,syntaxOf,spelling,String.append_assoc]
    rfl

def Writes (src : String) (fragment : moves.native.TaggedFragment) (out : String) :=
  Legal fragment ∧ moves.native.write writer src fragment = .ok out

theorem exactText {src fragment out} (h : Writes src fragment out) :
    out = src ++ syntaxOf fragment := by
  have eq := h.2
  rw [emitted src fragment h.1] at eq
  simpa using eq.symm

end GateStudy.FrameProof
#print axioms GateStudy.FrameProof.emitted
#print axioms GateStudy.FrameProof.exactText
