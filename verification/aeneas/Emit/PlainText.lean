import Emit.LoopProof
import Emit.Direct

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.ModuleProof
open GateStudy.Contract.Literal GateStudy.TableText GateStudy.SourceProof GateStudy.DecisionProof
open GateStudy.TreeProof GateStudy.LoopProof
namespace GateStudy.PlainText

/-- Parse a native loop up to the end of its adapter. -/
def parseNative (t : Option Table) : Reader SourceProof.Source := fun xs => do
  let rest ← eat PieceProof.openLoop xs
  let (blocks,tail) ← LoopProof.entries rest.length rest
  let last ← eat closing tail
  return (⟨t,blocks,.jump 0⟩,last)

def asNative (t : Option Table) (xs : List Char) : Option (Selector × List Char) :=
  match parseNative t xs with
  | some (a,last) => some (.native a,last)
  | none => none

/-- One reader for all untagged cases. Return the unconsumed module suffix. -/
def readFrom (text : List Char) : Option (Selector × List Char) :=
  match eat TableOnly.opening text with
  | none => none
  | some xs =>
    if xs.head? = some 'l' then asNative none xs
    else
      match reader xs with
      | none => none
      | some (t,rest) =>
        if rest.head? = some 't' then
          match eat TableOnly.closing rest with
          | none => none
          | some last => some (.plain (install TableOnly.base t) TableOnly.idle,last)
        else asNative (some t) rest

def read (text : String) : Option Selector :=
  match readFrom text.toList with
  | some (a,[]) => some a
  | _ => none

inductive Prefix : String → Option Table → Prop where
  | empty : Prefix "" none
  | table {text : String} {tag : Usize} (i : TableOnly.Input)
      (flag : selectors.table_tag i.count = .ok tag)
      (call : selectors.plain_table buffer "" i.keys i.cells i.width tag = .ok text) :
      Prefix text (some (TableText.view i.keys i.cells i.width tag))

variable {s next out : String} {blocks : Blocks} {t : Option Table}
    {rules : Routing.Rules n}

theorem table_prefix {text : String} {tag : Usize} (i : TableOnly.Input)
    (call : selectors.plain_table buffer "" i.keys i.cells i.width tag = .ok text)
    (tail : List Char) :
    (text.toList ++ tail).head? = some 'f' ∧
    reader (text.toList ++ tail) = some (TableText.view i.keys i.cells i.width tag,tail) := by
  have h := emitted i.keys i.cells i.width tag ""
  rw [call] at h
  have eq : text = source (TableText.view i.keys i.cells i.width tag) := by simpa using h
  rw [eq]
  refine ⟨?_,parsed_source _ (by simp [TableText.view,i.length]) tail⟩
  simp only [TableText.source,String.toList_append,List.append_assoc]
  rfl

def host (body plans : String) : Host := ⟨false,body,plans⟩

theorem loop_rest (pre : PlainText.Prefix s t) (start : TreeProof.Writes s .Start next)
    (calls : Calls next blocks out) (plans : String) (tail : List Char) :
    readFrom ((code (PlainText.host out plans)).toList ++ tail) =
      some (.native ⟨t,blocks,.jump 0⟩,tail) := by
  obtain ⟨body,eq,parse⟩ := LoopProof.parsed calls
  have full : code (PlainText.host out plans) =
      TableOnly.opening ++ s ++ PieceProof.openLoop ++ body ++ closing := by
    rw [eq,TreeProof.output start (by simp)]
    simp [PlainText.host,ModuleProof.code,TableOnly.opening,closing,PieceProof.literal,String.append_assoc]
  have hd (xs : List Char) : (PieceProof.openLoop.toList ++ xs).head? = some 'l' := rfl
  have size (xs : List Char) : body.length ≤ (body.toList ++ xs).length :=
    by rw [List.length_append]; exact Nat.le_add_right _ _
  simp only [readFrom,full,String.toList_append,List.append_assoc,eat_ok]
  cases pre with
  | empty =>
    simp only [show "".toList = [] from rfl,List.nil_append,hd,↓reduceIte,asNative,parseNative,eat_ok,
      Option.bind_eq_bind,Option.bind_some,parse _ (size _),pure]
  | table i flag call =>
    obtain ⟨first,found⟩ := PlainText.table_prefix i call
      (PieceProof.openLoop.toList ++ (body.toList ++ (closing.toList ++ tail)))
    simp only [first,show some 'f' ≠ some 'l' from by decide,↓reduceIte,found,hd,
      show some 'l' ≠ some 't' from by decide,asNative,parseNative,eat_ok,Option.bind_eq_bind,
      Option.bind_some,parse _ (size _),pure]

theorem direct_rest {i : TableOnly.Input} {h : Host} (w : TableOnly.Wrote i h) (tail : List Char) :
    readFrom ((code h).toList ++ tail) = some (.plain i.program TableOnly.idle,tail) := by
  obtain ⟨tag,text,flag,printed,plain,body⟩ := w.calls
  have full : code h = TableOnly.opening ++ text ++ TableOnly.closing := by
    simp [ModuleProof.code,plain,body,TableOnly.opening,TableOnly.closing,String.append_assoc]
  obtain ⟨hd,found⟩ := PlainText.table_prefix i printed (TableOnly.closing.toList ++ tail)
  obtain ⟨v,call,tagged⟩ := tag_value i.count
  rw [flag] at call
  have same : tag = v := by simpa using call
  subst v
  have first : (TableOnly.closing.toList ++ tail).head? = some 't' := rfl
  simp only [readFrom,full,String.toList_append,List.append_assoc,eat_ok,hd,show some 'f' ≠ some 'l' from by decide,
    ↓reduceIte,found,first]
  simp [install,TableOnly.Input.program,TableText.view,tagged,i.size,Function.comp_def]

theorem native (pre : Prefix s t) (start : Writes s .Start next) (calls : Calls next blocks out)
    (plans : String) :
    read (code (host out plans)) = some (.native ⟨t,blocks,.jump 0⟩) := by
  have eq := loop_rest pre start calls plans []
  simp only [List.append_nil] at eq
  simp [read,eq]

theorem direct {i : TableOnly.Input} {h : Host} (w : TableOnly.Wrote i h) :
    read (code h) = some (.plain i.program TableOnly.idle) := by
  have eq := direct_rest w []
  simp only [List.append_nil] at eq
  simp [read,eq]

variable {flags : Slice Bool}

/-- Table-only emission exits before the native dispatcher starts. -/
theorem directBuilt (build : PlainEmitProof.Build rules) (plans : String)
    (run : state.table buffer ColumnProof.intern build.locations flags ""
      (fun _ => none) = .ok (.Ok none,out)) :
    ∃ a, read (ModuleProof.code (host out plans)) = some a ∧ Built rules a := by
  cases Driver.table run with
  | direct w root =>
    let i := Direct.input w
    have wrote : TableOnly.Wrote i (host _ plans) :=
      ⟨⟨_,_,w.flag,w.printed,rfl,rfl⟩⟩
    have h : CellLayout.Entry rules (Direct.calls w) :=
      ⟨build,(SelectIds.selected w.selected).2.2 root,rfl⟩
    obtain ⟨a,hit,built⟩ := TableOnly.built wrote (CellLayout.layout h)
    rw [TableOnly.recover wrote] at hit
    exact ⟨a,(direct wrote).trans hit,built⟩

theorem prefixOfDriver {rows : TargetProof.States} {os : alloc.vec.Vec Usize}
    (run : state.table buffer ColumnProof.intern rows flags ""
      (fun _ => none) = .ok (.Ok (some os),s)) : ∃ t, Prefix s t := by
  cases Driver.table run with
  | empty => exact ⟨_,.empty⟩
  | native w => exact ⟨_,.table (Direct.input w) w.flag w.printed⟩

theorem nativeBuilt (build : PlainEmitProof.Build rules) (plans : String)
    {a : PlainEmitProof.Program}
    (emission : PlainArrayProof.Emission PlainEmitProof.view build.locations a)
    (pre : Prefix s t) (start : Writes s .Start next) (calls : Calls next blocks out)
    (labels : Labels a ⟨t,blocks,.jump 0⟩)
    (root : a.entry = .block 0)
    (present : (blocks.lookup 0).isSome) :
    ∃ result, read (ModuleProof.code (host out plans)) = some result ∧ Built rules result := by
  refine ⟨_,native pre start calls plans,.native build emission labels ?_⟩
  rw [root]
  exact .jump 0 present

end GateStudy.PlainText
#print axioms GateStudy.PlainText.directBuilt
#print axioms GateStudy.PlainText.prefixOfDriver
#print axioms GateStudy.PlainText.nativeBuilt
#print axioms GateStudy.PlainText.loop_rest
#print axioms GateStudy.PlainText.direct_rest
