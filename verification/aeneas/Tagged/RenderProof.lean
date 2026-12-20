import Shared.Writer
import Tagged.MovesProof
import Loops

open Aeneas Aeneas.Std GateStudy.Loops
namespace GateStudy.RenderProof

def writer : moves.render.Writer String where
  text out s := .ok (out ++ EmitterProof.decode s)
  decimal out i := .ok (out ++ toString i.val)

def register (j : Nat) := "r[" ++ toString j ++ "]"

def operand (eof : Bool) : TDFA.Source → String
  | .unset => "0"
  | .old i => register i
  | .boundary => if eof then "path.len()+1" else "i"

theorem operand_correct (out : String) (x : moves.Source) (eof : Bool) :
    moves.render.operand writer out x eof = .ok (out ++ operand eof (MovesProof.decode x)) := by
  cases x <;> cases eof <;>
    simp [moves.render.operand,moves.render.register,writer,operand,MovesProof.decode,
      register,String.append_assoc]

theorem assignment (l r : String) (j : Usize) (x : moves.Source) :
    moves.render.assignment writer l r j x =
      .ok (l ++ register j.val ++ ",", r ++ operand false (MovesProof.decode x) ++ ",") := by
  simp only [moves.render.assignment,moves.render.register,operand_correct]
  simp [writer,register,String.append_assoc]

def pairs : List TDFA.Source → String
  | a :: b :: rest => "(" ++ operand true a ++ "," ++ operand true b ++ ")," ++ pairs rest
  | _ => ""

private theorem loop (out : String) (values : Slice moves.Source) (j : Usize)
    (xs : List moves.Source) (tail : values.val.drop j.val = xs) (even : xs.length % 2 = 0) :
    moves.render.finish_loop writer out values j =
      .ok (out ++ pairs (xs.map MovesProof.decode)) := by
  rw [moves.render.finish_loop.eq_def]
  cases xs with
  | nil =>
    have stop : ¬ j < values.len := by simpa using tail
    simp [stop,pairs]
  | cons a xs =>
    cases xs with
    | nil => simp at even
    | cons b xs =>
      obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
      obtain ⟨_,cell',m,inc',rest'⟩ := slice_step rest
      have two : xs.length % 2 = 0 := by simp only [List.length_cons] at even; omega
      have text (s : String) (v : Str) : writer.text s v = .ok (s ++ EmitterProof.decode v) := rfl
      simp only [ite_eq_left lt,cell,cell',inc,inc',operand_correct,text,EmitterProof.decode_toStr,bind_ok]
      rw [loop _ values m xs rest' two]
      simp [pairs,String.append_assoc]
termination_by xs.length
decreasing_by
  have hj := next_inv inc
  have hk := next_inv inc'
  subst_vars
  simp
  scalar_tac

def answer (winner : Option Nat) (xs : List TDFA.Source) : String :=
  match winner with
  | none => "None"
  | some id => "Some((RouteId(" ++ toString id ++ "), Spans::new(&[" ++ pairs xs ++ "])))"

theorem finish (out : String) (winner : Option U32) (values : Slice moves.Source)
    (even : values.val.length % 2 = 0) :
    moves.render.finish writer out winner values = .ok
      (out ++ answer (winner.map (fun i => i.val)) (values.val.map MovesProof.decode)) := by
  cases winner with
  | none => simp [moves.render.finish,writer,answer]
  | some id =>
    have text (s : String) (v : Str) : writer.text s v = .ok (s ++ EmitterProof.decode v) := rfl
    have num (s : String) (v : Usize) : writer.decimal s v = .ok (s ++ toString v.val) := rfl
    have cast : (UScalar.cast .Usize id).val = id.val := by scalar_tac
    simp only [moves.render.finish,text,num,EmitterProof.decode_toStr,lift,bind_ok,cast,
      loop _ values 0#usize values.val (by simp) even]
    simp [answer,String.append_assoc]

open Aeneas.Std.WP

def tuple (writes : MovesProof.Writes) : String × String :=
  writes.foldl (fun out p =>
    (out.1 ++ register p.1 ++ ",",out.2 ++ operand false p.2 ++ ",")) ("","")

def sink : core.ops.function.FnMut (String × String) (Usize × moves.Source) Unit where
  FnOnceInst := ⟨fun _ _ => .ok ()⟩
  call_mut out p := do
    let result ← moves.render.assignment writer out.1 out.2 p.1 p.2
    .ok ((),result)

/-- Every tuple component is printed in the order of the proved sparse
    parallel assignment, including omissions, swaps and clears. -/
theorem tuple_correct (op : Slice moves.Source) :
    spec (moves.lower sink op ("","")) fun out =>
      out = tuple (MovesProof.sparse 0 (op.val.map MovesProof.decode)) := by
  have law (xs : MovesProof.Writes) (i : Usize) (x : moves.Source) :
      sink.call_mut (tuple xs) (i,x) =
      .ok ((),tuple (xs ++ [(i.val,MovesProof.decode x)])) := by
    simp [sink,assignment,tuple]
  simpa [tuple] using MovesProof.loop_correct sink tuple law op [] 0#usize op.val (by simp)

/-- Connect the emitted operand strings and the register semantics of
    the same ordered, duplicate-free assignment. -/
theorem rendered_transfer (op : Slice moves.Source) :
    spec (moves.lower sink op ("","")) fun out =>
      ∃ writes, out = tuple writes ∧
      writes.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ a ∈ writes, a.1 < op.val.length) ∧
      ∀ (target pos : Nat) (old : TDFA.Bank),
        MovesProof.execute writes old pos =
          TDFA.transfer ⟨target,op.val.map MovesProof.decode⟩ old pos := by
  have order := MovesProof.loop_correct MovesProof.traceWrites id (by intros; rfl)
    op [] 0#usize op.val (by simp)
  obtain ⟨writes,eq,correct⟩ := spec_exists (spec_and order (MovesProof.lower_correct op))
  apply spec_mono (tuple_correct op)
  intro out text
  exact ⟨writes,by simpa [eq] using text,correct⟩

#print axioms assignment
#print axioms finish
#print axioms tuple_correct
#print axioms rendered_transfer
end GateStudy.RenderProof
