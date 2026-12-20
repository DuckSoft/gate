import Plain.ClassScan
import Emit.TableOnly

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.PlainLayoutProof GateStudy.PlainArrayProof
open GateStudy.TargetProof GateStudy.RowCells GateStudy.WalkVec GateStudy.Spec
namespace GateStudy.CellLayout

/-- Inputs and outputs at the boundary of the Rust table loops.
    The dictionary starts empty and all 256 class bytes start at zero. -/
structure Calls (rows : States) (i : TableOnly.Input) where
  ids : Words
  initial : ClassScan.Class
  start : Vec Usize
  representatives : Vec Usize
  tag : Usize
  offsets : Words
  blank : Words
  before : Addresses
  after : Addresses
  empty : Vec Usize
  out : Vec Usize
  unique : ids.val.Nodup
  width : i.width.val = representatives.val.length
  count : i.count.val = ids.val.length * (i.width.val + 1)
  limit : i.count.val ≤ 4 * 1024 * 1024
  length : initial.val.length = 256
  zero : ∀ x ∈ initial.val, x.val = 0
  noColumns : start.val = []
  classify : state.columns ColumnProof.intern rows ids initial start (fun _ => none) =
    .ok (i.keys,representatives)
  fresh : ∀ x ∈ before.val, x = none
  init : empty.val = []
  flag : selectors.table_tag i.count = .ok tag
  targets : state.targets rows ids i.width tag blank before = .ok (offsets,after)
  cells : state.cells rows ids representatives.slice after empty = .ok out
  data : i.cells.val = out.val

variable {rows : States} {i : TableOnly.Input}

theorem flag (c : Calls rows i) : c.tag.val = i.program.tag := by
  obtain ⟨x,run,eq⟩ := TableText.tag_value i.count
  rw [c.flag] at run
  have same : c.tag = x := by simpa using run
  rw [same,eq,i.size];rfl

noncomputable def packed (c : Calls rows i) :
    ArrayData (plan rows c.ids.val i.width.val) i.program := by
  obtain ⟨_,bound,columns,keys⟩ :=
    ClassScan.columns c.length c.zero c.noColumns c.classify
  have h := TargetProof.targets c.unique c.targets
  have addresses := ready c.fresh h
  obtain ⟨closed,flat⟩ := RowCells.cells addresses (cols := c.representatives.slice) bound c.init c.cells
  refine {
    ids := c.ids.val
    dest := dest rows
    reps := c.representatives.val.map byte
    table := by simp [plan]
    closed := closed
    offset := by simp [plan,c.width]
    columns := columns
    cells := ?_
    width := by simp [TableOnly.Input.program,c.width]
    keys := fun _ => keys
    limit := ?_
    flag := ?_
  }
  · rw [← flag c];erw [← flat]
    simp [TableOnly.Input.program,values,c.data]
  · simpa [c.count,c.width] using c.limit
  · simp only [TableOnly.Input.program,← i.size,c.count,c.width,List.length_map]

variable {n : Nat} {rules : Routing.Rules n}

/-- Relate each partition row to the Rust state used for table emission.
    There are no hypotheses about decoded cells or terminal recognition. -/
structure Entry (rules : Routing.Rules n) (c : Calls rows i) where
  build : PlainEmitProof.Build rules
  first : c.ids.val.head? = some 0#usize
  states : rows = build.locations

theorem Entry.matches {c : Calls rows i} (h : Entry rules c) (q : Usize) (r : state.State)
    (pos : h.build.locations.val[q.val]? = some r) :
    ∃ row, rows.val[q.val]? = some row ∧ row.winner = PlainEmitProof.view.output r ∧
    ∀ b, Path.graphic b → row.next.val[b.toNat]? =
      some (PlainEmitProof.view.edge r (ControlProof.column 0 b)).1 := by
  refine ⟨r,by rw [h.states];exact pos,rfl,?_⟩
  intro b valid
  have lt : b.toNat < r.next.val.length := by
    simp [Path.graphic,UInt8.le_iff_toNat_le] at valid
    simp
    omega
  simp [PlainEmitProof.view,ControlProof.column,List.getElem?_eq_getElem lt]

variable {c : Calls rows i}

noncomputable def layout (h : Entry rules c) : TableOnly.Rows rules i where
  build := h.build
  plan := plan rows c.ids.val i.width.val
  packed := packed c
  entry := by
    have e := h.first
    cases eq : c.ids.val with
    | nil => simp [eq] at e
    | cons x xs => simp [eq] at e; simp [plan,e]
  initial := by
    have e := h.first
    cases eq : c.ids.val with
    | nil => simp [eq] at e
    | cons x xs => simp [eq] at e; simp [plan,e]
  winner q r pos := by
    obtain ⟨row,at_q,win,_⟩ := h.matches q r pos
    simp [plan,at_q,win]
  destination q r pos b hb := by
    obtain ⟨row,at_q,_,edge⟩ := h.matches q r pos
    change dest rows q b = _
    simp [dest,at_q,edge b hb]
  terminal q r pos t b hb := by
    obtain ⟨row,at_q,_,_⟩ := h.matches q r pos
    have small : b.toNat < 128 := by
      simp [Path.graphic,UInt8.le_iff_toNat_le] at hb
      omega
    have stop : StateProof.stop row q = true := by simpa [plan,at_q] using t
    change dest rows q b = _
    simp [dest,at_q,StateProof.stopped stop _ small]

theorem selection {host : ModuleProof.Host} (w : TableOnly.Wrote i host) (h : Entry rules c)
    (p : Path.Bytes) (valid : Path.Canonical p) :
    (TableOnly.read (ModuleProof.code host)).bind (fun a => a.run p n) =
      some (Routing.select rules p) :=
  TableOnly.selection w (layout h) p valid

end GateStudy.CellLayout
#print axioms GateStudy.CellLayout.packed
#print axioms GateStudy.CellLayout.selection
