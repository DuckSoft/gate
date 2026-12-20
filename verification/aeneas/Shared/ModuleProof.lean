import Router.Funs
import Shared.Writer

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.EmitterProof
namespace GateStudy.ModuleProof

def buffer : selectors.Writer String where
  text out s := .ok (out ++ decode s)
  decimal out i := .ok (out ++ toString i.val)
  position out := UScalar.tryMk .Usize out.utf8ByteSize

structure Host where
  tagged : Bool
  body : String
  plans : String

def header (i : Nat) :=
  "#[allow(unused_mut, unused_variables, unused_assignments, clippy::never_loop, clippy::question_mark)]\nfn host_" ++
  toString i ++ "(path: &[u8]) -> Option<(RouteId,Spans)> {\n"

def code (h : Host) :=
  if h.tagged then h.body
  else "fn plain(path:&[u8])->Option<RouteId>{ " ++ h.body ++
    " }\nplain(path).map(|id| (id,Spans::new(&[])))"

def entry (i : Nat) (h : Host) :=
  (if i = 0 then "" else ", ") ++ "Selector { run:host_" ++ toString i ++
    ", plans:&[" ++ h.plans ++ "] }"

def function (i : Nat) (h : Host) := header i ++ code h ++ "}\n"

def footer (table : String) :=
  "static SELECTORS: [Selector; SITE.hosts.len()] = [" ++ table ++ "];\n"

theorem finish (s : String) (t : Str) :
    selectors.finish buffer s t = .ok (s ++ footer (decode t)) := by
  simp [selectors.finish,buffer,footer,String.append_assoc]

variable {s t s' t' : String} {i start stop : Usize} {body plans : Str} {tagged : Bool}

private theorem size {x : Nat} {v : Usize} (h : UScalar.tryMk .Usize x = Result.ok v) : v.val = x := by
  unfold UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst v
  simp

theorem append
    (run : selectors.append buffer s t i tagged body plans = .ok ((start,stop),s',t')) :
    let h : Host := ⟨tagged,decode body,decode plans⟩
    s' = s ++ function i.val h ∧ t' = t ++ entry i.val h ∧
    start.val = (s ++ header i.val).utf8ByteSize ∧
    stop.val = (s ++ header i.val ++ code h).utf8ByteSize := by
  dsimp only
  simp only [selectors.append,buffer,decode_toStr,bind_ok] at run
  obtain ⟨u,first,run⟩ := bind_inv run
  have written : ∀ pre : String,
      (if tagged then Result.ok (pre ++ decode body)
       else Result.ok (pre ++ "fn plain(path:&[u8])->Option<RouteId>{ " ++ decode body ++
          " }\nplain(path).map(|id| (id,Spans::new(&[])))")) =
        Result.ok (pre ++ code ⟨tagged,decode body,decode plans⟩) := by
    intro pre
    cases tagged <;> simp [code,String.append_assoc]
  rw [written] at run
  simp only [bind_ok] at run
  obtain ⟨v,last,run⟩ := bind_inv run
  have zero : i = 0#usize ↔ i.val = 0 := ⟨by intro h; simp [h],
    fun h => UScalar.eq_of_val_eq (by simp [h])⟩
  by_cases eq : i = 0#usize <;> simp [eq] at run <;>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := run <;>
    simp [function,entry,header,← zero,eq, size first,size last,String.append_assoc]

def functions : Nat → List Host → String
  | _, [] => ""
  | j, h::hs => function j h ++ functions (j+1) hs

def entries : Nat → List Host → String
  | _, [] => ""
  | j, h::hs => entry j h ++ entries (j+1) hs

def source (hs : List Host) := functions 0 hs ++ footer (entries 0 hs)

/-- The Rust caller enumerates the slice in host order. Each step
    passes the exact two buffers returned by the previous call. -/
inductive Calls : Nat → List Host → String → String → List (Nat × Nat) → String → Prop where
  | done {s out : String} {t : Str} {j : Nat} :
      selectors.finish buffer s t = .ok out → Calls j [] s (decode t) [] out
  | more {s t mid rows out : String} {i a b : Usize} {body plans : Str}
      {tagged : Bool} {hs ranges} :
      selectors.append buffer s t i tagged body plans = .ok ((a,b),mid,rows) →
      Calls (i.val+1) hs mid rows ranges out →
      Calls i.val (⟨tagged,decode body,decode plans⟩::hs) s t ((a.val,b.val)::ranges) out

def spans : Nat → List Host → String → List (Nat × Nat)
  | _,[],_ => []
  | j,h::hs,s =>
    let start := s ++ header j
    (start.utf8ByteSize,(start ++ code h).utf8ByteSize) ::
      spans (j+1) hs (s ++ function j h)

theorem calls {j hs ranges out} (run : Calls j hs s t ranges out) :
    out = s ++ functions j hs ++ footer (t ++ entries j hs) ∧ ranges = spans j hs s := by
  induction run with
  | done last => simp [finish] at last; simp [← last,functions,entries,spans]
  | more one _ ih =>
    obtain ⟨mid,rows,lo,hi⟩ := append one
    simp only [functions,entries,spans,ih.1,ih.2,mid,rows,lo,hi,String.append_assoc]
    constructor <;> trivial

theorem exact_source {hs ranges out} (run : Calls 0 hs "" "" ranges out) :
    out.toUTF8 = (source hs).toUTF8 ∧ ranges = spans 0 hs "" := by
  simpa [source] using And.intro (congrArg String.toUTF8 (calls run).1) (calls run).2

private theorem extract (before chunk after : String) :
    (before ++ chunk ++ after).toUTF8.extract before.utf8ByteSize
      (before ++ chunk).utf8ByteSize = chunk.toUTF8 := by
  change ((before.toByteArray ++ chunk.toByteArray) ++ after.toByteArray).extract
    before.toByteArray.size (before.toByteArray ++ chunk.toByteArray).size = chunk.toByteArray
  rw [ByteArray.extract_append_size_left,ByteArray.extract_append_eq_right rfl
    (by simp)]

def RangeFor (out : String) (h : Host) (bounds : Nat × Nat) :=
  out.toUTF8.extract bounds.1 bounds.2 = (code h).toUTF8

theorem exported {j hs ranges out} (run : Calls j hs s t ranges out) :
    List.Forall₂ (RangeFor out) hs ranges := by
  induction run with
  | done => exact .nil
  | @more pre table mid rows out id a b body plans tagged hs ranges one rest ih =>
    obtain ⟨left,_,lo,hi⟩ := append one
    refine .cons ?_ ih
    let h : Host := ⟨tagged,decode body,decode plans⟩
    have outEq := (calls rest).1
    rw [left] at outEq
    unfold RangeFor
    dsimp only
    rw [outEq,lo,hi]
    let suffix := "}\n" ++ functions (id.val+1) hs ++ footer (rows ++ entries (id.val+1) hs)
    simpa only [function,suffix,h,String.append_assoc] using extract (pre ++ header id.val) (code h) suffix

#print axioms GateStudy.ModuleProof.exact_source
#print axioms GateStudy.ModuleProof.exported
end GateStudy.ModuleProof
