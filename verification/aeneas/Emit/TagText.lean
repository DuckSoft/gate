import Emit.TagTree
import Emit.DecisionProof

open GateStudy.Contract.Literal GateStudy.TableText GateStudy.DispatchText
open GateStudy.BranchProof GateStudy.LexProof GateStudy.TagTree GateStudy.DecisionProof
namespace GateStudy.TagText

def bank := "let mut r=[0usize;"
def bankEnd := "];\n"
def direct := "table(path,0,"
def dispatch := "let mut state=0usize; let mut i=0usize;\n'_dispatch: loop {match state {\n"
def finish := "_=>unreachable!(),}}"

abbrev Blocks := List (Nat × Body)

def entries : Nat → Reader Blocks
  | 0, _ => none
  | fuel+1, xs => do
    match untilText beginProgram xs with
    | none =>
      let tail ← eat finish xs
      return ([],tail)
    | some (i,rest) =>
      let (body,rest) ← readBody fuel rest
      let rest ← eat close rest
      let (blocks,tail) ← entries fuel rest
      return ((i,body)::blocks,tail)

inductive Labels : Blocks → String → Prop where
  | empty : Labels [] finish
  | cons {body text blocks rest} (i : Nat) (printed : Printed body text) (later : Labels blocks rest) :
      Labels ((i,body)::blocks) (toString i ++ beginProgram ++ text ++ close ++ rest)

theorem labels_ok {blocks text} (h : Labels blocks text) : Parses entries blocks text := by
  induction h with
  | empty =>
    intro fuel bound tail
    have : 0 < finish.length := by decide
    cases fuel with
    | zero => omega
    | succ n =>
      have stop : untilText beginProgram (finish.toList ++ tail) = none := rfl
      simp only [entries,stop,eat_ok,Option.bind_eq_bind,Option.bind_some,pure]
  | cons i printed later ih =>
    intro fuel bound tail
    simp only [String.length_append,show beginProgram.length = 4 from rfl] at bound
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [entries,String.toList_append,List.append_assoc,
        until_ok beginProgram _ _ (by decide),Option.bind_eq_bind,Option.bind_some,
        parsed printed n (by omega),eat_ok,ih n (by omega),pure]

def readEntry (t : Option PackedProof.Table) (size : Nat) (xs : List Char) : Option (Program × List Char) := do
  if xs.head? = some 't' then
    let rest ← eat direct xs
    let (addr,tail) ← untilText ",&mut r)" rest
    return (⟨t,size,[],.table addr⟩,tail)
  else
    let rest ← eat dispatch xs
    let (blocks,tail) ← entries rest.length rest
    return (⟨t,size,blocks,.jump 0⟩,tail)

def readBank (t : Option PackedText.Parts) (xs : List Char) : Option (Program × List Char) := do
  let rest ← eat bank xs
  let (size,rest) ← untilText bankEnd rest
  match t with
  | none => readEntry none size rest
  | some parts =>
    if parts.bank = size then readEntry (some (PackedText.install parts)) size rest else none

def readFrom : Reader Program := fun xs => do
  if xs.head? = some 's' then
    let (parts,rest) ← PackedText.read xs
    readBank (some parts) rest
  else readBank none xs

def read (text : String) : Option Selector :=
  match readFrom text.toList with
  | some (p,[]) => some (.captured p)
  | _ => none

inductive Entry (t : Option PackedProof.Table) (size : Nat) : Program → String → Prop where
  | table (addr : Nat) :
    Entry t size ⟨t,size,[],.table addr⟩ (direct ++ toString addr ++ ",&mut r)")
  | native {blocks text} (labels : Labels blocks text) :
    Entry t size ⟨t,size,blocks,.jump 0⟩ (dispatch ++ text)

inductive Output : Program → String → Prop where
  | native {program size text} (entry : Entry none size program text) :
      Output program (bank ++ toString size ++ bankEnd ++ text)
  | packed {program text} (parts : PackedText.Parts)
      (length : parts.classes.length = 128) (valid : ∀ r ∈ parts.exits, Valid r)
      (entry : Entry (some (PackedText.install parts)) parts.bank program text) :
      Output program (PackedText.source parts ++ bank ++ toString parts.bank ++ bankEnd ++ text)

variable {t : Option PackedProof.Table} {size : Nat} {program : Program} {text : String}

theorem entry_ok (h : Entry t size program text) (tail : List Char) :
    readEntry t size (text.toList ++ tail) = some (program,tail) := by
  cases h with
  | table addr =>
    have hd (xs : List Char) : (direct.toList ++ xs).head? = some 't' := rfl
    simp only [readEntry,String.toList_append,List.append_assoc,hd,↓reduceIte,
      eat_ok,Option.bind_eq_bind,Option.bind_some,until_ok ",&mut r)" _ _ (by decide),pure]
  | @native blocks text labels =>
    have hd (xs : List Char) : (dispatch.toList ++ xs).head? ≠ some 't' := by
      change some 'l' ≠ some 't'
      decide
    have len : text.length ≤ (text.toList ++ tail).length :=
      by rw [List.length_append]; exact Nat.le_add_right _ _
    simp only [readEntry,String.toList_append,List.append_assoc,hd,↓reduceIte,eat_ok,
      Option.bind_eq_bind,Option.bind_some,labels_ok labels _ len,pure]

theorem rest (h : Output program text) (tail : List Char) :
    readFrom (text.toList ++ tail) = some (program,tail) := by
  cases h with
  | native entry =>
    have hd (xs : List Char) : (bank.toList ++ xs).head? ≠ some 's' := by
      change some 'l' ≠ some 's'
      decide
    simp only [readFrom,String.toList_append,List.append_assoc,hd,↓reduceIte,readBank,
      eat_ok,Option.bind_eq_bind,Option.bind_some,until_ok bankEnd _ _ (by decide),
      entry_ok entry]
  | packed parts length valid entry =>
    have hd (xs : List Char) : ((PackedText.source parts).toList ++ xs).head? = some 's' := by
      simp only [PackedText.source,ByteText.source,ByteText.literal,String.toList_append,List.append_assoc]
      rfl
    simp only [readFrom,String.toList_append,List.append_assoc,hd,↓reduceIte,
      PackedText.roundtrip parts length valid,Option.bind_eq_bind,Option.bind_some,readBank,
      eat_ok,until_ok bankEnd _ _ (by decide),entry_ok entry]

theorem roundtrip (h : Output program text) : read text = some (.captured program) := by
  have eq := rest h []
  simp only [List.append_nil] at eq
  simp [read,eq]

end GateStudy.TagText
#print axioms GateStudy.TagText.rest
#print axioms GateStudy.TagText.roundtrip
