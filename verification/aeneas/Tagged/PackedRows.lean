import Tagged.Readback

open Aeneas Aeneas.Std Aeneas.Std.WP GateStudy.Spec GateStudy.HandoffProof GateStudy.PackedProof
namespace GateStudy.PackedRows

variable {L : Type} {code : Code L} {t : Table}

/-- Read the zero-extended little-endian chunk, then execute the extracted
    bit-field reader. The two bounds exclude truncation by the usize casts. -/
structure Chunk (t : Table) (i dst op : Usize) where
  word : U64
  shift : U32
  same : t.shift = shift.val
  bits : shift.val < 64
  inside : (i.val+1) * t.size ≤ t.data.length
  bytes : little ((t.data.drop (i.val*t.size)).take t.size) = word.val
  low : word.val % 2 ^ shift.val < Usize.size
  high : word.val / 2 ^ shift.val < Usize.size
  decoded : cells.unpack word shift = .ok (dst,op)

theorem cell {i dst op : Usize} (c : Chunk t i dst op) :
    t.cell i.val = some (dst.val,op.val) := by
  have facts := CellsProof.unpack c.word c.shift c.bits c.low c.high
  rw [c.decoded,spec_ok] at facts
  simp only [Table.cell,c.inside,↓reduceIte,c.bytes,c.same,facts.1,facts.2]

def CommandAt (t : Table) (op : Usize) : Command → Prop
  | .skip => op.val = 0
  | .assign ws => op.val ≠ 0 ∧ t.programs op.val = some ws

theorem dispatch {op : Usize} {cmd : Command} (h : CommandAt t op cmd) :
    t.command op.val = some cmd := by
  cases cmd with
  | skip => simp [Table.command,show op.val = 0 from h]
  | assign => simp [Table.command,h.1,h.2]

/-- The two callbacks are independent. One reads from emitted bytes,
    the other obtains a location and operation from the graph. -/
structure Checked (code : Code L) (t : Table) (mode : L → Prop) (address : L → Nat)
    (l : L) (finish : Usize) where
  R : Type
  E : Type
  reader : Readback.Lookup R
  read : R
  edge : Readback.Lookup E
  expected : E
  classes : Slice U8
  base : Usize
  width : Usize
  pos : base.val = address l
  columns : width.val = t.width
  size : classes.val.length = 94
  keys : ∀ i (hi : i < classes.val.length), ∃ c : UInt8,
    t.classes[33+i]? = some c ∧ c.toNat = classes.val[i].val
  call : cells.verify reader edge base width classes finish read expected = .ok ()
  bytes : ∀ i dst op, reader.call read i = .ok (dst,op) → Nonempty (Chunk t i dst op)
  graph : ∀ (k dst op : Usize), k.val < 94 → edge.call expected k = .ok (dst,op) →
    mode (code.next l k.val) ∧ dst.val = address (code.next l k.val) ∧
      CommandAt t op (code.command l k.val)

variable {mode : L → Prop} {address : L → Nat} {l : L} {finish : Usize}

theorem eof (r : Checked code t mode address l finish) :
    t.cell (address l + t.width) = some (finish.val,0) := by
  obtain ⟨i,pos,hit⟩ := (Readback.row _ _ _ _ _ _ _ _ r.call).1
  obtain ⟨chunk⟩ := r.bytes _ _ _ hit
  rw [r.pos,r.columns] at pos
  rw [← pos]
  exact cell chunk

theorem byte (r : Checked code t mode address l finish) (b : UInt8) (ok : Path.graphic b) :
    let k := b.toNat - 33
    mode (code.next l k) ∧ t.byte (address l) b =
      some (address (code.next l k),code.command l k) := by
  simp [Path.graphic,UInt8.le_iff_toNat_le] at ok
  let k := b.toNat - 33
  have bound : k < r.classes.val.length := by rw [r.size]; unfold k; omega
  obtain ⟨c,key,col⟩ := r.keys k bound
  obtain ⟨j,i,dst,op,index,_,pos,hit,expected⟩ :=
    (Readback.row _ _ _ _ _ _ _ _ r.call).2 k bound
  obtain ⟨chunk⟩ := r.bytes _ _ _ hit
  obtain ⟨next,target,cmd⟩ := r.graph _ _ _ (by rw [index,← r.size]; exact bound) expected
  rw [index] at next target cmd
  rw [show 33+k = b.toNat by unfold k; omega] at key
  rw [r.pos,← col] at pos
  refine ⟨next,?_⟩
  simp only [Table.byte,key,Option.bind_eq_bind,Option.bind_some,← pos,cell chunk,
    dispatch cmd,target,pure]
  rfl

/-- Terminal locations use the finish address directly. Other locations
    must have a successful verification of the physical row. -/
structure Rows (code : Code L) (t : Table) where
  mode : L → Prop
  address : L → Nat
  terminal : ∀ l, mode l → (t.count ≤ address l ↔ code.terminal l = true)
  exit : L → Usize
  direct : ∀ l, mode l → t.count ≤ address l → address l = (exit l).val
  lookup : ∀ l, mode l → ∃ i r, (exit l).val = t.count + i ∧ t.results[i]? = some r ∧
    r.winner = (code.exit l).winner ∧ r.values = (code.exit l).values
  verify : ∀ l, mode l → address l < t.count →
    Nonempty (Checked code t mode address l (exit l))

def packing (rows : Rows code t) : Packing code t where
  isTable := rows.mode
  address := rows.address
  terminal := rows.terminal
  output l inside := by
    obtain ⟨i,r,idx,hit,finish⟩ := rows.lookup l inside
    have result : t.result (rows.exit l).val = some r := by
      simp [Table.result,idx,hit]
    refine ⟨r,?_,finish⟩
    rw [Table.endRow]
    split
    · rename_i live
      obtain ⟨row⟩ := rows.verify l inside live
      simp [eof row,result]
    · rename_i done
      rw [rows.direct l inside (Nat.le_of_not_gt done)]
      exact result
  cell l inside live b valid := by
    obtain ⟨row⟩ := rows.verify l inside live
    exact byte row b valid

end GateStudy.PackedRows
#print axioms GateStudy.PackedRows.cell
#print axioms GateStudy.PackedRows.dispatch
#print axioms GateStudy.PackedRows.eof
#print axioms GateStudy.PackedRows.byte
#print axioms GateStudy.PackedRows.packing
