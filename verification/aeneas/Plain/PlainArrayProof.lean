import Plain.ColumnsProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.ControlProof
open GateStudy.PlainEmitProof GateStudy.PlainLayoutProof
namespace GateStudy.PlainArrayProof

/-- A column is identified by the complete vector of destination IDs,
    ordered by table rows. Keys in the class map are these vectors. -/
abbrev Edge := Usize → UInt8 → Usize

def signature (ids : List Usize) (dest : Edge) (b : UInt8) :=
  ids.map fun q => dest q b

def index (ids : List Usize) (dest : Edge) (reps : List UInt8) (b : UInt8) :=
  (reps.map (signature ids dest)).idxOf (signature ids dest b)

theorem represented (ids : List Usize) (dest : Edge) (reps : List UInt8) (b : UInt8)
    (seen : signature ids dest b ∈ reps.map (signature ids dest)) :
    ∃ c, reps[index ids dest reps b]? = some c ∧
      ∀ q ∈ ids, dest q c = dest q b := by
  have lt := List.idxOf_lt_length_iff.mpr seen
  have same := List.getElem_idxOf lt
  rw [List.getElem_map] at same
  have room : index ids dest reps b < reps.length := by simpa [index] using lt
  refine ⟨_,List.getElem?_eq_getElem room,?_⟩
  exact List.map_inj_left.mp same

def payload (p : Plan) (dest : Edge) (reps : List UInt8) (flag : Nat) (q : Usize) :=
  reps.map (fun b => cell p flag (dest q b)) ++ [encode (p.winner q)]

def flatten (ids : List Usize) (p : Plan) (dest : Edge) (reps : List UInt8) (flag : Nat) :=
  ids.flatMap (payload p dest reps flag)

variable {p : Plan} {dest : Edge} {reps : List UInt8} {flag : Nat}

theorem size (ids : List Usize) :
    (flatten ids p dest reps flag).length = ids.length * (reps.length+1) := by
  induction ids with
  | nil => simp [flatten]
  | cons q ids ih =>
    rw [show flatten (q::ids) p dest reps flag =
      payload p dest reps flag q ++ flatten ids p dest reps flag from rfl,
      List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp [payload]

private theorem at_cell (ids : List Usize) (q : Usize) (j : Nat)
    (present : q ∈ ids) (bound : j ≤ reps.length) :
    (flatten ids p dest reps flag)[ids.idxOf q * (reps.length+1) + j]? =
      (payload p dest reps flag q)[j]? := by
  induction ids with
  | nil => simp at present
  | cons x xs ih =>
    rw [show flatten (x::xs) p dest reps flag =
      payload p dest reps flag x ++ flatten xs p dest reps flag from rfl,List.idxOf_cons]
    by_cases eq : x = q
    · subst x
      simp only [beq_self_eq_true,↓reduceIte,Nat.zero_mul,Nat.zero_add]
      apply List.getElem?_append_left
      simp [payload,bound]
    · have no : (x == q) = false := by simp [eq]
      simp only [no,Bool.false_eq_true,↓reduceIte,Nat.succ_mul]
      have len : (payload p dest reps flag x).length = reps.length+1 := by simp [payload]
      rw [List.getElem?_append_right (by omega),len]
      convert ih (by simpa [Ne.symm eq] using present) using 2
      omega


def classes (ids : List Usize) (dest : Edge) (reps : List UInt8) :=
  (List.range 256).map fun k =>
    if k < 128 then UInt8.ofNat (index ids dest reps (UInt8.ofNat k)) else 0

/-- Column numbering follows first insertion. The proof works for any
    representative order, as long as the class map uses the same order. -/
structure ArrayData (p : Plan) (a : Program) where
  ids : List Usize
  dest : Edge
  reps : List UInt8
  table : ∀ q, p.table q = true ↔ q ∈ ids
  closed : ∀ q ∈ ids, ∀ c ∈ reps, dest q c ∈ ids
  offset : ∀ q ∈ ids, p.offset q = ids.idxOf q * (reps.length+1)
  columns : reps = ColumnsProof.representatives (signature ids dest)
  cells : a.data = flatten ids p dest reps a.tag
  width : a.width = reps.length
  keys : ids ≠ [] → a.classes = classes ids dest reps
  limit : ids.length * (reps.length+1) ≤ 4 * 1024 * 1024
  flag : a.tag = tag (ids.length * (reps.length+1))

variable {a : Program} {q : Usize}

theorem ArrayData.cover (d : ArrayData p a) (b : UInt8) (valid : Path.graphic b) :
    signature d.ids d.dest b ∈ d.reps.map (signature d.ids d.dest) := by
  rw [d.columns]
  exact ColumnsProof.has _ valid

theorem ArrayData.count (d : ArrayData p a) : d.reps.length ≤ 128 := by
  rw [d.columns]
  exact ColumnsProof.count _

theorem ArrayData.length (d : ArrayData p a) :
    a.data.length = d.ids.length * (d.reps.length+1) := by rw [d.cells,size]

theorem ArrayData.inside (d : ArrayData p a) (h : p.table q = true) :
    p.offset q < a.data.length := by
  have mem := (d.table q).mp h
  rw [d.offset q mem,d.length]
  exact Nat.mul_lt_mul_of_pos_right (List.idxOf_lt_length_iff.mpr mem) (by omega)

theorem ArrayData.eof (d : ArrayData p a) (h : p.table q = true) :
    a.data[p.offset q + a.width]? = some (encode (p.winner q)) := by
  have mem := (d.table q).mp h
  rw [d.offset q mem,d.width,d.cells,at_cell _ _ _ mem (by omega),payload,
    List.getElem?_append_right (by simp)]
  simp

theorem ArrayData.stored (d : ArrayData p a) (h : p.table q = true)
    (b : UInt8) (graphic : Path.graphic b) :
    p.table (d.dest q b) = true ∧ ∃ k, a.classes[b.toNat]? = some k ∧
      a.data[p.offset q + k.toNat]? = some (cell p a.tag (d.dest q b)) := by
  have mem := (d.table q).mp h
  obtain ⟨c,get,equal⟩ := represented _ _ _ _ (d.cover b graphic)
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have valid : b.toNat < 128 := by
    simp [Path.graphic,UInt8.le_iff_toNat_le] at graphic
    omega
  let j := index d.ids d.dest d.reps b
  have room : j < 256 := Nat.lt_of_lt_of_le lt (Nat.le_trans d.count (by decide))
  have repr : (UInt8.ofNat j).toNat = j := by simp [Nat.mod_eq_of_lt room]
  have dest := equal q mem
  refine ⟨(d.table _).mpr (dest ▸ d.closed q mem c (List.mem_of_getElem? get)),
    UInt8.ofNat j,?_,?_⟩
  · rw [d.keys (List.ne_nil_of_mem mem),classes,List.getElem?_map]
    simp [b.toNat_lt,valid,j]
  · rw [repr,d.offset q mem,d.cells,at_cell _ _ _ mem (Nat.le_of_lt lt),payload,
      List.getElem?_append_left (by simpa using lt),List.getElem?_map]
    simp [get,dest]

variable {S : Type} {v : View S (Option U32)} {rows : Slice S}

/-- Remaining native-block and plan obligations. No indexed reads of
    CLASS or DATA occur in these premises. -/
structure Emission (v : View S (Option U32)) (rows : Slice S) (a : Program) where
  plan : Plan
  packed : ArrayData plan a
  entry : a.entry = location plan 0#usize
  winner : ∀ (q : Usize) r, rows.val[q.val]? = some r →
    plan.winner q = (v.output r).map UScalar.val
  destination : ∀ (q : Usize) r, rows.val[q.val]? = some r → ∀ b, Path.graphic b →
    packed.dest q b = (v.edge r (column 0 b)).1
  terminal : ∀ (q : Usize) r, rows.val[q.val]? = some r → plan.terminal q = true →
    ∀ b, Path.graphic b → packed.dest q b = q
  answer : ∀ (q : Usize) r, rows.val[q.val]? = some r → Visit plan v rows q → a.answer q.val = plan.winner q
  native : ∀ (q : Usize) r, rows.val[q.val]? = some r → Visit plan v rows q →
    GroupProof.Grouped 0 128 (a.block q.val) Prod.fst
      (fun k => packed.dest q (UInt8.ofNat k)) (jump plan)

theorem Emission.compiled (e : Emission v rows a) :
    Compiled e.plan v rows a where
  entry := e.entry
  winner := e.winner
  terminal q r read stop b graphic :=
    (e.destination q r read b graphic).symm.trans (e.terminal q r read stop b graphic)
  answer := e.answer
  native := by
    intro q r read mode b graphic
    rw [← e.destination q r read b graphic]
    have bound : b.toNat < 128 := by
      simp [Path.graphic,UInt8.le_iff_toNat_le] at graphic
      omega
    simpa using (e.native q r read mode).choose_correct b.toNat (Nat.zero_le _) bound
  flag := by rw [e.packed.length,e.packed.flag]
  limit := by rw [e.packed.length]; exact e.packed.limit
  inside _ h := e.packed.inside h
  output _ h := e.packed.eof h
  stored := by
    intro q r read mode b graphic
    rw [← e.destination q r read b graphic]
    exact e.packed.stored mode b graphic

#print axioms Emission.compiled
#print axioms represented
#print axioms ArrayData.inside
#print axioms ArrayData.eof
#print axioms ArrayData.stored
end GateStudy.PlainArrayProof
