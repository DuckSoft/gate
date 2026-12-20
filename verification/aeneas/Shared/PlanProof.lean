import Shared.Writer
import Contract.Literal

open Aeneas Aeneas.Std generator GateStudy.EmitterProof GateStudy.Loops
namespace GateStudy.PlanProof

inductive Piece where
  | text (s : String)
  | group (slot : Nat)

abbrev Plan := List Piece
abbrev Plans := List (Option Plan)

def piece : plans.Piece → Piece
  | .Text s => .text s
  | .Group k => .group k.val

def plan (t : plans.Template) : Plan :=
  (alloc.vec.Vec.deref t.pieces).val.map piece

def argument : Piece → String
  | .text s => "Piece::Text(" ++ Native.quote s
  | .group k => "Piece::Group(" ++ toString k

def items : Plan → String
  | [] => ""
  | p :: ps => argument p ++ ")," ++ items ps

def render : Plans → String
  | [] => ""
  | none :: ts => "None," ++ render ts
  | some ps :: ts => "Some(&[" ++ items ps ++ "])," ++ render ts

theorem borrowed {s : String} {v : Str} (ok : alloc.string.String.as_str s = .ok v) :
    decode v = s := by
  simp only [alloc.string.String.as_str] at ok
  split at ok
  · have injective {x y : Str} (h : (Result.ok x : Result Str) = .ok y) : x = y := by simpa using h
    rw [← injective ok]
    exact decode_bytes _ _ (Slice.from_val _ _)
  · simp at ok

private theorem pieces (s : Slice plans.Piece) (i : Usize) (xs : List plans.Piece)
    (tail : s.val.drop i.val = xs) (src out : String)
    (call : plans.pieces_loop writer src s i = .ok out) :
    out = src ++ items (xs.map piece) := by
  induction xs generalizing i src with
  | nil =>
    have ended : ¬ i < s.len := by simpa using (List.drop_eq_nil_iff.mp tail)
    rw [plans.pieces_loop.eq_def] at call
    simpa [ended,items] using call.symm
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [plans.pieces_loop.eq_def] at call
    simp only [ite_eq_left lt,cell,bind_ok] at call
    have text (a : String) (v : Str) : writer.text a v = .ok (a ++ decode v) := rfl
    have num (a : String) (j : Usize) : writer.decimal a j = .ok (a ++ toString j.val) := rfl
    cases x with
    | Text t =>
      simp only [text,decode_toStr,bind_ok] at call
      obtain ⟨value,arg,call⟩ := bind_inv call
      obtain ⟨v,ok,eq⟩ := bind_inv arg
      rw [literal_correct,borrowed ok] at eq
      simp at eq
      subst value
      simp only [inc,bind_ok] at call
      simpa [piece,items,argument,String.append_assoc] using ih k rest _ call
    | Group j =>
      simp only [text,num,decode_toStr,inc,bind_ok] at call
      simpa [piece,items,argument,String.append_assoc] using ih k rest _ call

private theorem rows (s : Slice (Option plans.Template)) (i : Usize)
    (xs : List (Option plans.Template)) (tail : s.val.drop i.val = xs)
    (src out : String) (call : plans.write_loop writer src s i = .ok out) :
    out = src ++ render (xs.map (Option.map plan)) := by
  induction xs generalizing i src with
  | nil =>
    have ended : ¬ i < s.len := by simpa using (List.drop_eq_nil_iff.mp tail)
    rw [plans.write_loop.eq_def] at call
    simpa [ended,render] using call.symm
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [plans.write_loop.eq_def] at call
    have text (a : String) (v : Str) : writer.text a v = .ok (a ++ decode v) := rfl
    cases x with
    | none =>
      simp only [ite_eq_left lt,cell,bind_ok,text,decode_toStr,inc] at call
      simpa [render,String.append_assoc] using ih k rest _ call
    | some t =>
      simp only [ite_eq_left lt,cell,bind_ok,text,decode_toStr] at call
      obtain ⟨value,arg,call⟩ := bind_inv call
      obtain ⟨body,emit,eq⟩ := bind_inv arg
      have h := pieces (alloc.vec.Vec.deref t.pieces) 0#usize (alloc.vec.Vec.deref t.pieces).val (by simp) _ _ emit
      simp at eq
      subst value body
      simp only [inc,bind_ok] at call
      simpa [render,plan,String.append_assoc] using ih k rest _ call

private theorem any (s : Slice (Option plans.Template)) (i : Usize)
    (xs : List (Option plans.Template)) (tail : s.val.drop i.val = xs) :
    plans.has_plan_loop s i = .ok (xs.any Option.isSome) := by
  induction xs generalizing i with
  | nil =>
    have ended : ¬ i < s.len := by simpa using (List.drop_eq_nil_iff.mp tail)
    rw [plans.has_plan_loop.eq_def]
    simp [ended]
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [plans.has_plan_loop.eq_def]
    cases x <;> simp [lt,cell,inc,core.option.Option.is_some,ih k rest]

def entries (s : Slice (Option plans.Template)) : Plans :=
  if s.val.any Option.isSome then s.val.map (Option.map plan) else []

theorem emitted {s : Slice (Option plans.Template)} {out : String}
    (call : plans.write writer "" s = .ok out) : out = render (entries s) := by
  have hit := any s 0#usize s.val (by simp)
  rw [plans.write,plans.has_plan,hit,bind_ok] at call
  unfold entries
  split at call
  · rename_i has
    rw [ite_eq_left has]
    simpa using rows s 0#usize _ (by simp) "" out call
  · rename_i absent
    rw [ite_eq_right absent]
    simpa [render] using call.symm

end GateStudy.PlanProof
#print axioms GateStudy.PlanProof.borrowed
#print axioms GateStudy.PlanProof.emitted
