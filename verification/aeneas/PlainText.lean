import LoopProof
import Direct

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.ModuleProof
open GateStudy.TableText GateStudy.SourceProof GateStudy.DecisionProof
open GateStudy.TreeProof GateStudy.LoopProof
namespace GateStudy.PlainText

/-- One reader for all three untagged cases. Only the complete generated
    function body is supplied. No route data or flags guide decoding. -/
def read (body : String) : Option Selector :=
  match eat TableOnly.opening body.toList with
  | none => none
  | some xs =>
    if xs.head? = some 'l' then (parseLoop none xs).map Selector.native
    else
      match reader xs with
      | none => none
      | some (table,rest) =>
        if rest = TableOnly.closing.toList then
          some (.plain (install TableOnly.base table) TableOnly.idle)
        else (parseLoop (some table) rest).map Selector.native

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

theorem native (pre : Prefix s t) (start : Writes s .Start next) (calls : Calls next blocks out)
    (plans : String) :
    read (code (host out plans)) = some (.native ⟨t,blocks,.jump 0⟩) := by
  obtain ⟨body,eq,first,parsed⟩ := LoopProof.recover start calls t
  have full : code (host out plans) = TableOnly.opening ++ s ++ body ++ closing := by
    simp [host,ModuleProof.code,eq,TableOnly.opening,closing,String.append_assoc]
  have hd : (body.toList ++ closing.toList).head? = some 'l' := by
    cases h : body.toList <;> simp_all only [List.cons_append,List.head?_cons,
      List.head?_nil,reduceCtorEq,Option.some.injEq]
  have different : body.toList ++ closing.toList ≠ TableOnly.closing.toList := by
    intro h
    rw [h] at hd
    change some 't' = some 'l' at hd
    contradiction
  simp only [read,full,String.toList_append,List.append_assoc,eat_ok]
  cases pre with
  | empty =>
    simp only [show "".toList = [] from rfl,List.nil_append,hd,↓reduceIte,parsed,Option.map_some]
  | table i flag call =>
    obtain ⟨first,found⟩ := table_prefix i call (body.toList ++ closing.toList)
    simp only [first,show some 'f' ≠ some 'l' from by decide,↓reduceIte,found,
      different,parsed,Option.map_some]

theorem direct {i : TableOnly.Input} {h : Host} (w : TableOnly.Wrote i h) :
    read (code h) = some (.plain i.program TableOnly.idle) := by
  obtain ⟨tag,text,flag,printed,plain,body⟩ := w.calls
  have full : code h = TableOnly.opening ++ text ++ TableOnly.closing := by
    simp [ModuleProof.code,plain,body,TableOnly.opening,TableOnly.closing,String.append_assoc]
  obtain ⟨hd,found⟩ := table_prefix i printed TableOnly.closing.toList
  obtain ⟨v,call,tagged⟩ := tag_value i.count
  rw [flag] at call
  have same : tag = v := by simpa using call
  subst v
  simp only [read,full,String.toList_append,List.append_assoc,eat_ok,hd,show some 'f' ≠ some 'l' from by decide,↓reduceIte,found]
  simp [install,TableOnly.Input.program,TableText.view,tagged,i.size,Function.comp_def]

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
