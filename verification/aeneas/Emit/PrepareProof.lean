import Emit.BindProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.PlainEmitProof GateStudy.PlainLayoutProof
open GateStudy.PlainArrayProof GateStudy.TargetProof GateStudy.RowCells GateStudy.WalkVec
namespace GateStudy.PrepareProof

abbrev Blocks := Nat → NativeProof.Block Instruction

def native (rows : States) (blocks : Blocks) (a : Program) : Program :=
  { a with
    entry := .block 0
    block := blocks
    answer := fun i => rows.val[i]?.bind fun r => r.winner.map UScalar.val }

variable {rows : States} {flags : Slice Bool} {os : Vec Usize} {s : String}

/-- The same flags and addresses are used by the Rust dispatcher and
    by the table. No initial value of a non-table offset is needed. -/
structure Prepared (rows : States) (flags : Slice Bool) (os : Vec Usize) (s : String) where
  ids : List Usize
  width : Nat
  base : Program
  table : Option TableText.Table
  pre : PlainText.Prefix s table
  root : 0#usize ∉ ids
  selected : ∀ q : Usize, q ∈ ids ↔ flags.val[q.val]? = some true
  offsets : ∀ q ∈ ids, ∃ off, os.val[q.val]? = some off ∧ off.val = ids.idxOf q * (width + 1)
  compatible : ∀ q ∈ ids, ∃ t, table = some t ∧ SourceProof.SameTable base t
  packed : ArrayData (plan rows ids width) base
  targets : packed.dest = dest rows

noncomputable def empty (rows : States) (os : Vec Usize)
    (reps : List UInt8) (cols : reps = ColumnsProof.representatives (signature [] (dest rows)))
    (absent : ∀ q : Usize, flags.val[q.val]? ≠ some true) : Prepared rows flags os "" :=
  { ids := [], width := 0
    base := { TableOnly.base with width := reps.length, tag := tag 0 }
    table := none
    pre := .empty
    root := by simp
    selected := by simp [absent]
    offsets := by simp
    compatible := by simp
    packed := {
      ids := [], dest := dest rows, reps := reps
      table := by simp [plan]
      closed := by simp
      offset := by simp
      columns := cols
      cells := rfl
      width := rfl
      keys := by simp
      limit := by simp
      flag := by simp
    }
    targets := rfl }

noncomputable def mixed (w : Driver.Writes rows flags os s)
    (root : flags.val[0]? = some false) : Prepared rows flags os s :=
  let i := Direct.input w
  let c := Direct.calls w
  { ids := w.ids.val, width := w.reps.len.val
    base := i.program
    table := some (TableText.view i.keys i.cells i.width w.tag)
    pre := .table i w.flag w.printed
    root := by
      rw [(SelectIds.selected w.selected).2.1]
      simp [root]
    selected := (SelectIds.selected w.selected).2.1
    offsets := by
      intro q mem
      have h := TargetProof.targets (SelectIds.selected w.selected).1 w.targets
      obtain ⟨_,off,_,_,hit,offset,_⟩ := h.present q mem
      exact ⟨off,hit,offset⟩
    compatible := by
      intro q _
      refine ⟨_,rfl,?_,rfl,rfl,CellLayout.flag c⟩
      simp [TableText.view,TableOnly.Input.program,Function.comp_def]
    packed := CellLayout.packed c
    targets := rfl }

theorem prepare (run : state.table ModuleProof.buffer ColumnProof.intern rows flags ""
    (fun _ => none) = .ok (.Ok (some os),s)) : Nonempty (Prepared rows flags os s) := by
  cases Driver.table run with
  | empty absent => exact ⟨empty _ _ _ rfl absent⟩
  | native w root => exact ⟨mixed w root⟩

variable (p : Prepared rows flags os s) (blocks : Blocks)

noncomputable def Prepared.layout (p : Prepared rows flags os s) := plan rows p.ids p.width
def Prepared.program (p : Prepared rows flags os s) (blocks : Blocks) := native rows blocks p.base

noncomputable def rebound (d : ArrayData x a) (rows : States) (blocks : Blocks) :
    ArrayData x (native rows blocks a) where
  ids := d.ids
  dest := d.dest
  reps := d.reps
  table := d.table
  closed := d.closed
  offset := d.offset
  columns := d.columns
  cells := d.cells
  width := d.width
  keys := d.keys
  limit := d.limit
  flag := d.flag

noncomputable def Grouping (p : Prepared rows flags os s) (blocks : Blocks) : Type :=
  ∀ (q : Usize) r, rows.val[q.val]? = some r → Visit p.layout PlainEmitProof.view rows q →
    GroupProof.Grouped 0 128 (blocks q.val) Prod.fst
      (fun k => dest rows q (UInt8.ofNat k)) (jump p.layout)

noncomputable def emission (grouped : Grouping p blocks) :
    Emission PlainEmitProof.view rows (p.program blocks) where
  plan := p.layout
  packed := rebound p.packed rows blocks
  entry := by simp [Prepared.program,native,location,Prepared.layout,plan,p.root]
  winner q r pos := by simp [Prepared.layout,plan,pos,PlainEmitProof.view]
  destination q r pos b hb := by
    change p.packed.dest q b = _
    have lt : b.toNat < r.next.val.length := by
      simp [Path.graphic, UInt8.le_iff_toNat_le] at hb
      simp
      omega
    simp [p.targets,dest,pos,PlainEmitProof.view,ControlProof.column,List.getElem?_eq_getElem lt]
  terminal q r pos t b hb := by
    have small : b.toNat < 128 := by
      simp [Path.graphic,UInt8.le_iff_toNat_le] at hb
      omega
    have stop : StateProof.stop r q = true := by simpa [Prepared.layout,plan,pos] using t
    change p.packed.dest q b = _
    simp [p.targets,dest,pos,StateProof.stopped stop _ small]
  answer _ _ _ _ := rfl
  native q r pos visit := by
    change GroupProof.Grouped _ _ _ _ (fun k => p.packed.dest q (UInt8.ofNat k)) _
    rw [p.targets]
    exact grouped q r pos visit

theorem handoff (q : Usize) (enabled : flags.val[q.val]? = some true)
    (off : Usize) (read : os.val[q.val]? = some off) :
    jump p.layout q = .table off.val ∧
    ∃ t, p.table = some t ∧ SourceProof.SameTable (p.program blocks) t := by
  have mem := (p.selected q).mpr enabled
  obtain ⟨k,ok,eq⟩ := p.offsets q mem
  rw [read] at ok
  cases ok
  obtain ⟨t,h,same⟩ := p.compatible q mem
  exact ⟨by simp [jump,Prepared.layout,plan,mem,eq],t,h,⟨same.classes,same.data,same.width,same.tag⟩⟩

open GateStudy.DecisionProof

theorem built {rules : Routing.Rules n} (build : Build rules) (plans : String)
    {flags : Slice Bool} {os : Vec Usize} (prep : Prepared build.locations flags os s)
    (grouped : Grouping prep blocks) {next out labels}
    (start : TreeProof.Writes s .Start next)
    (loop : BindProof.Started (prep.program blocks) prep.table next labels out) :
    ∃ result, PlainText.read (ModuleProof.code (PlainText.host out plans)) = some result ∧
      Built rules result :=
  BindProof.built build plans (emission prep blocks grouped) rfl prep.pre start loop

end GateStudy.PrepareProof
#print axioms GateStudy.PrepareProof.prepare
#print axioms GateStudy.PrepareProof.handoff
#print axioms GateStudy.PrepareProof.built
