import Emit.Driver
import Emit.CellLayout

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.Loops GateStudy.Driver
open GateStudy.TargetProof GateStudy.RowCells GateStudy.WalkVec GateStudy.DecisionProof

namespace GateStudy.Direct

variable {rows : States} {flags : Slice Bool} {os : Vec Usize} {text : String}

theorem lengths (w : Writes rows flags os text) :
    w.keys.val.length = 256 ∧ w.count.val = w.data.val.length := by
  obtain ⟨len,bounded,_,_⟩ := ClassScan.columns fresh.1 fresh.2 (by rfl) w.classify
  have filled := targets (SelectIds.selected w.selected).1 w.targets
  have addresses := ready w.fresh filled
  have flat := (RowCells.cells addresses (cols := w.reps.slice) bounded (by rfl) w.cells).2
  have size := congrArg List.length flat
  rw [PlainArrayProof.size,List.length_map] at size
  rw [values,List.length_map] at size
  exact ⟨len,w.size.trans size.symm⟩

def input (w : Writes rows flags os text) : TableOnly.Input :=
  ⟨w.keys,w.data.slice,w.reps.len,w.count,(lengths w).1,(lengths w).2⟩

def calls (w : Writes rows flags os text) : CellLayout.Calls rows (input w) where
  ids := w.ids.slice
  initial := zeros.to_slice
  start := alloc.vec.Vec.new Usize
  representatives := w.reps
  tag := w.tag
  offsets := os.slice
  blank := w.blank
  before := w.before
  after := w.after
  empty := alloc.vec.Vec.new Usize
  out := w.data
  unique := (SelectIds.selected w.selected).1
  width := by simp [input,alloc.vec.Vec.val]
  count := by simpa [input,alloc.vec.Vec.val] using w.size
  limit := w.capacity
  length := fresh.1
  zero := fresh.2
  noColumns := rfl
  classify := w.classify
  fresh := w.fresh
  init := rfl
  flag := w.flag
  targets := w.targets
  cells := w.cells
  data := rfl

variable {n : Nat} {rules : Routing.Rules n}

/-- A successful direct emission for a partition entered through a table.
    The only source supplied to the reader is the Rust driver's result. -/
theorem built (build : PlainEmitProof.Build rules) (plans : String)
    (run : state.table ModuleProof.buffer ColumnProof.intern build.locations flags ""
      (fun _ => none) = .ok (.Ok none,text)) :
    ∃ a, TableOnly.read (ModuleProof.code ⟨false,text,plans⟩) = some a ∧ Built rules a := by
  cases Driver.table run with
  | direct w root =>
    have order := SelectIds.selected w.selected
    have h : CellLayout.Entry rules (calls w) := {
      build := build
      first := order.2.2 root
      states := rfl
    }
    exact TableOnly.built ⟨⟨_,_,w.flag,w.printed,rfl,rfl⟩⟩ (CellLayout.layout h)

theorem selection (build : PlainEmitProof.Build rules) (plans : String)
    (run : state.table ModuleProof.buffer ColumnProof.intern build.locations flags ""
      (fun _ => none) = .ok (.Ok none,text))
    (path : Path.Bytes) (valid : Path.Canonical path) :
    (TableOnly.read (ModuleProof.code ⟨false,text,plans⟩)).bind (fun a => a.run path n) =
      some (Routing.select rules path) := by
  obtain ⟨a,parse,correct⟩ := built build plans run
  rw [parse,Option.bind_some]
  exact DecisionProof.selection correct valid

end GateStudy.Direct
#print axioms GateStudy.Direct.built
#print axioms GateStudy.Direct.selection
