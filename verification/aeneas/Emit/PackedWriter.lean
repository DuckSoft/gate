import Emit.TagCalls
open Aeneas Aeneas.Std GateStudy.RenderProof GateStudy.DispatchText
open GateStudy.FrameProof GateStudy.PackedText
open GateStudy.EmitterProof (decode decode_toStr)
namespace GateStudy.PackedWriter

theorem cell (bs : List UInt8) (size mask : Usize) (shift : U32)
    (low : mask.val = 2 ^ shift.val - 1) :
    moves.packed.cell writer (ByteText.literal bs) size mask shift =
      .ok (ByteText.source ⟨bs,size.val,shift.val⟩) := by
  have cast : (UScalar.cast .Usize shift).val = shift.val := by scalar_tac
  simp [moves.packed.cell,writer,lift,cast,low,ByteText.source,ByteText.cellStart,
    ByteText.cellChunk,ByteText.cellValue,ByteText.cellHigh,ByteText.cellEnd,String.append_assoc]

theorem result (src : String) (i : Usize) (r : moves.graph.Finish) (valid : Valid (decoded r)) :
    moves.packed.result writer src i r =
      .ok (src ++ toString i.val ++ beginAnswer ++ answer (decoded r).1 (decoded r).2 ++ endAnswer) := by
  have even := valid.1
  simp only [decoded,List.length_map] at even
  have text (s : String) (v : Str) : writer.text s v = .ok (s ++ EmitterProof.decode v) := rfl
  have num (s : String) (v : Usize) : writer.decimal s v = .ok (s ++ toString v.val) := rfl
  simp only [moves.packed.result,text,num,decode_toStr,bind_ok,finish _ _ _ even,decoded,
    beginAnswer,endAnswer]

theorem dispatch (src : String) (bank count width : Usize) (ops exits : Str) :
    moves.packed.dispatch writer src bank count width ops exits =
      .ok (src ++ tableStart ++ toString bank.val ++ loopStart ++ toString count.val ++ eof ++
        toString width.val ++ step ++ decode ops ++ leave ++ toString count.val ++ returns ++
        decode exits ++ done) := by
  simp [moves.packed.dispatch,writer,tableStart,loopStart,eof,step,leave,returns,done]

inductive Operations : String → Programs → String → Prop where
  | nil (s) : Operations s [] s
  | cons {src u v w out rest} {i : Usize} {cmd : HandoffProof.Command}
      (label : Writes src (.Label i) u) (tuple : TagCalls.Parallel u cmd v)
      (close : Writes v .Close w) (more : Operations w rest out) :
      Operations src ((i.val,BranchProof.writes cmd)::rest) out

theorem operations {src ops out} (h : Operations src ops out) :
    out = src ++ commands ops := by
  induction h with
  | nil => simp [commands]
  | cons label tuple close more ih =>
    rw [ih,exactText close,TagCalls.transfer tuple,exactText label]
    simp [commands,syntaxOf,TagTree.emit,endProgram,TagTree.close,String.append_assoc]

inductive Exits : Nat → String → List Answer → String → Prop where
  | nil (n s) : Exits n s [] s
  | cons {src u out rest} {i : Usize} {r : moves.graph.Finish} (valid : Valid (decoded r))
      (call : moves.packed.result writer src i r = .ok u)
      (more : Exits (i.val+1) u rest out) : Exits i.val src (decoded r :: rest) out

theorem exits {n src rs out} (h : Exits n src rs out) :
    out = src ++ answers n rs ∧ ∀ r ∈ rs, Valid r := by
  induction h with
  | nil => simp [answers]
  | cons valid call more ih =>
    rw [result _ _ _ valid] at call
    constructor
    · rw [ih.1]
      simp at call
      simp [answers,← call,String.append_assoc]
    · exact List.forall_mem_cons.mpr ⟨valid,ih.2⟩

inductive Classes : String → List Nat → String → Prop where
  | array (copy : core.marker.Copy U8) (cast : core.convert.Into U8 Usize)
      (value : U8 → Usize) (convert : ∀ x, cast.into x = .ok (value x))
      (faithful : ∀ x, (value x).val = x.val)
      (s : Slice U8) (len : s.val.length = 128) (src out : String)
      (call : selectors.array copy cast ModuleProof.buffer (src ++ classStart) s = .ok out) :
      Classes src (s.val.map UScalar.val) out

theorem classes {src cls out} (h : Classes src cls out) :
    out = src ++ classStart ++ ArrayProof.literal cls ∧ cls.length = 128 := by
  cases h with
  | array copy cast value convert faithful s len src out call =>
    rw [ArrayProof.printed cast value copy convert] at call
    exact ⟨by simpa [faithful] using call.symm,by simpa using len⟩

/-- Byte escaping is the library boundary. The operation and exit
    buffers are passed to the writer by UTF-8 string slices. -/
inductive Render : Parts → String → Prop where
  | calls {bs cells cls header ops rs out} {size mask bank count width : Usize}
      {shift : U32} {movesText resultsText : Str} (low : mask.val = 2 ^ shift.val - 1)
      (data : moves.packed.cell writer (ByteText.literal bs) size mask shift = .ok cells)
      (array : Classes cells cls header)
      (programs : Operations "" ops (decode movesText))
      (results : Exits 0 "" rs (decode resultsText))
      (call : moves.packed.dispatch writer header bank count width movesText resultsText = .ok out) :
      Render ⟨⟨bs,size.val,shift.val⟩,cls,bank.val,count.val,width.val,ops,rs⟩ out

theorem emitted {p out} (trace : Render p out) :
    out = source p ∧ p.classes.length = 128 ∧ ∀ r ∈ p.exits, Valid r := by
  cases trace with
  | calls low data array programs results call =>
    obtain ⟨header,len⟩ := classes array
    obtain ⟨text,valid⟩ := exits results
    have ops := operations programs
    rw [cell _ _ _ _ low] at data
    rw [dispatch,header,ops,text,String.empty_append,String.empty_append] at call
    refine ⟨?_,len,valid⟩
    simp at data
    rw [← data] at call
    simp at call
    exact call.symm

end GateStudy.PackedWriter
#print axioms GateStudy.PackedWriter.cell
#print axioms GateStudy.PackedWriter.result
#print axioms GateStudy.PackedWriter.dispatch
#print axioms GateStudy.PackedWriter.operations
#print axioms GateStudy.PackedWriter.exits
#print axioms GateStudy.PackedWriter.classes
#print axioms GateStudy.PackedWriter.emitted
