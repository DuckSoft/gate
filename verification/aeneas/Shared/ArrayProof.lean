import Shared.ModuleProof
import Contract.Literal

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.ModuleProof GateStudy.EmitterProof
open GateStudy.Contract.Literal
namespace GateStudy.ArrayProof

variable {T : Type} (cast : core.convert.Into T Usize) (value : T → Usize)

def items : Bool → List Nat → String
  | _, [] => ""
  | first, n::ns => (if first then "" else ", ") ++ toString n ++ items false ns

def literal (ns : List Nat) := "[" ++ items true ns ++ "]"

private theorem txt (s : String) (x : Str) : buffer.text s x = .ok (s ++ decode x) := rfl
private theorem dec (s : String) (x : Usize) : buffer.decimal s x = .ok (s ++ toString x.val) := rfl

private theorem loop (convert : ∀ x, cast.into x = .ok (value x))
    (s : Slice T) (xs : List T) (i : Usize) (tail : s.val.drop i.val = xs) (out : String) :
    selectors.array_loop cast buffer out s i =
      .ok (out ++ items (i == 0#usize) (xs.map fun x => (value x).val)) := by
  induction xs generalizing out i with
  | nil =>
    have stop : ¬ i < s.len := by simpa using tail
    rw [selectors.array_loop.eq_def]; simp [stop,items]
  | cons x xs ih =>
    obtain ⟨lt,at_i,j,add,rest⟩ := slice_step tail
    have ne : j ≠ 0#usize := by
      have eq := next_inv add
      intro h; simp [h] at eq
    rw [selectors.array_loop.eq_def]
    have step : ∀ out, selectors.array_loop cast buffer out s j = .ok (out ++ items false (xs.map fun x => (value x).val)) := by
      have nz : (j == 0#usize) = false := by simp [ne]
      simpa only [nz] using ih j rest
    simp only [ite_eq_left lt]
    by_cases h : i = 0#usize
    · subst i
      simp [at_i,add,convert,dec,step,items,String.append_assoc]
    · simp [at_i,add,convert,txt,decode_toStr,dec,step,items,String.append_assoc,h]

theorem printed (copy : core.marker.Copy T) (convert : ∀ x, cast.into x = .ok (value x))
    (s : Slice T) (out : String) :
    selectors.array copy cast buffer out s =
      .ok (out ++ literal (s.val.map fun x => (value x).val)) := by
  unfold selectors.array
  simp only [txt,bind_ok]
  rw [loop cast value convert s s.val 0#usize (by simp)]
  simp [literal,decode_toStr,String.append_assoc]

def list : Nat → Reader (List Nat)
  | 0, ']'::tail => some ([],tail)
  | 0, _ => none
  | n+1, cs => do
      let (x,rest) ← number 10 cs
      if n = 0 then
        match rest with
        | ']'::tail => some ([x],tail)
        | _ => none
      else
        match rest with
        | ','::' '::more =>
            let (xs,tail) ← list n more
            some (x::xs,tail)
        | _ => none

def parse (n : Nat) : Reader (List Nat)
  | '['::tail => list n tail
  | _ => none

private theorem parseItems (ns : List Nat) (tail : List Char) :
    list ns.length ((items true ns).toList ++ ']' :: tail) = some (ns,tail) := by
  induction ns with
  | nil => rfl
  | cons x ns ih =>
    cases ns with
    | nil =>
      have num := decimal x ']' tail (by decide)
      simp at num
      simp [list,items,num]
    | cons y ys =>
      have num := decimal x ',' (' ' :: ((items true (y::ys)).toList ++ ']' :: tail)) (by decide)
      simp [items] at num ih
      rw [List.length_cons,list]
      simp [items,num,ih]

theorem parsed (ns : List Nat) (tail : List Char) :
    parse ns.length ((literal ns).toList ++ tail) = some (ns,tail) := by
  simpa [literal,parse] using parseItems ns tail

/-- The label matrix or class array can be read using its declared
    length, independently of the text that follows the closing bracket. -/
theorem roundtrip (copy : core.marker.Copy T) (convert : ∀ x, cast.into x = .ok (value x))
    (s : Slice T) (out : String) :
    ∃ text : String, selectors.array copy cast buffer out s = .ok (out ++ text) ∧
      ∀ tail, parse s.val.length (text.toList ++ tail) =
        some (s.val.map (fun x => (value x).val),tail) := by
  refine ⟨_, printed cast value copy convert s out, ?_⟩
  intro tail
  simpa using parsed (s.val.map (fun x => (value x).val)) tail

end GateStudy.ArrayProof

#print axioms GateStudy.ArrayProof.roundtrip
