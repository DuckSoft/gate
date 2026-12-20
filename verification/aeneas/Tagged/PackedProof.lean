import Tagged.HandoffProof

open GateStudy.Spec GateStudy.TDFA GateStudy.HandoffProof
namespace GateStudy.PackedProof

/-- Semantics of the generated little-endian cell reader. Each entry
    contains the address in the low bits and a program ID above it. -/
structure Table where
  data : List UInt8
  size : Nat
  shift : Nat
  width : Nat
  count : Nat
  classes : List UInt8
  programs : Nat → Option MovesProof.Writes
  results : List Row

def little (bytes : List UInt8) : Nat :=
  bytes.foldr (fun x n => x.toNat + 256 * n) 0

def Table.cell (t : Table) (index : Nat) : Option (Nat × Nat) :=
  if (index+1) * t.size ≤ t.data.length then
    let x := little ((t.data.drop (index * t.size)).take t.size)
    some (x % (2 ^ t.shift), x / (2 ^ t.shift))
  else none

def Table.command (t : Table) (op : Nat) : Option Command :=
  if op = 0 then some .skip else (t.programs op).map .assign

def Table.result (t : Table) (address : Nat) : Option Row :=
  if t.count ≤ address then t.results[address - t.count]? else none

def Table.byte (t : Table) (s : Nat) (b : UInt8) :
    Option (Nat × Command) := do
  let c ← t.classes[b.toNat]?
  let (destination,op) ← t.cell (s + c.toNat)
  return (destination,← t.command op)

def Table.endRow (t : Table) (s : Nat) : Option Row := do
  if s < t.count then
    let (destination,_) ← t.cell (s + t.width)
    t.result destination
  else t.result s

def run (t : Table) (s : Nat) (bank : Bank) (pos : Nat) :
    Path.Bytes → Option Output
  | [] => (t.endRow s).map fun r => finish r bank pos
  | b :: bs =>
    if s < t.count then do
      let (destination,cmd) ← t.byte s b
      run t destination (applyCmd cmd bank pos) (pos+1) bs
    else (t.result s).map fun r => finish r bank (pos + (b :: bs).length)

variable {L : Type} {code : Code L} {t : Table}

/-- Local obligations for the packed suffix, including handoff addresses.
    Finish addresses may be shared by unrelated locations. -/
structure Packing (code : Code L) (t : Table) where
  isTable : L → Prop
  address : L → Nat
  terminal : ∀ l, isTable l → (t.count ≤ address l ↔ code.terminal l = true)
  output : ∀ l, isTable l → ∃ r, t.endRow (address l) = some r ∧
    r.winner = (code.exit l).winner ∧ r.values = (code.exit l).values
  cell : ∀ l, isTable l → address l < t.count → ∀ b, Path.graphic b →
    let k := b.toNat - 33
    isTable (code.next l k) ∧ t.byte (address l) b =
      some (address (code.next l k),code.command l k)

theorem suffix (pack : Packing code t) (l : L) (entry : pack.isTable l)
    (bank : Bank) (pos : Nat) (p : Path.Bytes) (graphic : p.all Path.graphic) :
    run t (pack.address l) bank pos p = some (execute code l bank pos p) := by
  induction p generalizing l bank pos with
  | nil =>
    obtain ⟨r,atEnd,winner,values⟩ := pack.output l entry
    simp [run,execute,atEnd,finish,winner,values]
  | cons b bs ih =>
    by_cases inside : pack.address l < t.count
    · have no : code.terminal l = false := by
        simpa using mt (pack.terminal l entry).mpr (Nat.not_le.mpr inside)
      obtain ⟨hb,tail⟩ := Bool.and_eq_true_iff.mp graphic
      obtain ⟨next,cell⟩ := pack.cell l entry inside b hb
      simp [run,execute,inside,no,cell,ih _ next _ _ tail]
    · have yes := (pack.terminal l entry).mp (Nat.le_of_not_lt inside)
      obtain ⟨r,atEnd,winner,values⟩ := pack.output l entry
      simp [Table.endRow,inside] at atEnd
      simp [run,execute,inside,yes,atEnd,finish,winner,values]

/-- Logical little-endian representation of the low bytes of a word. -/
def bytes (value : Nat) : Nat → List UInt8
  | 0 => []
  | size+1 => UInt8.ofNat value :: bytes (value / 256) size

theorem roundtrip (size value : Nat) (fits : value < 256 ^ size) :
    little (bytes value size) = value := by
  induction size generalizing value with
  | zero =>
    have eq : value = 0 := by simp at fits; omega
    subst value
    rfl
  | succ size ih =>
    have lt : value / 256 < 256 ^ size := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using fits
    change (UInt8.ofNat value).toNat + 256 * little (bytes (value / 256) size) = value
    rw [UInt8.toNat_ofNat',ih _ lt]
    exact Nat.mod_add_div value 256

theorem read_cell (t : Table) (i address op : Nat)
    (low : address < 2 ^ t.shift)
    (fits : address + 2 ^ t.shift * op < 256 ^ t.size)
    (inside : (i+1) * t.size ≤ t.data.length)
    (stored : (t.data.drop (i * t.size)).take t.size =
      bytes (address + 2 ^ t.shift * op) t.size) :
    t.cell i = some (address,op) := by
  rw [Table.cell,ite_eq_left inside,stored,roundtrip _ _ fits]
  have nz : 0 < 2 ^ t.shift := by simp
  simp [Nat.add_mul_div_left _ _ nz,Nat.mod_eq_of_lt low,Nat.div_eq_of_lt low]

theorem table_selection {n : Nat} {rules : Routing.Rules n} {g h : Machine}
    (build : TaggedProof.Build rules g) (steps : ReductionProof.Reduces g h)
    (layout : Layout code h) (pack : Packing code t) (root : pack.isTable code.entry)
    {p : Path.Bytes} (valid : Path.Canonical p) :
    (run t (pack.address code.entry) (fun _ => 0) 0 p).bind (decode n p.length) =
      some (Routing.select rules p) := by
  rw [suffix pack _ root _ _ _ (Path.canonical_of_success valid).2.2]
  exact selection build steps layout valid

#print axioms roundtrip
#print axioms read_cell
#print axioms suffix
#print axioms table_selection
end GateStudy.PackedProof
