import Emit.RegisterProof

open GateStudy.Spec GateStudy.TDFA GateStudy.HandoffProof GateStudy.BranchProof
open GateStudy.RegisterProof
namespace GateStudy.FiniteProof

/-- Largest representable offset, inclusive. Zero represents absence.
    The Rust cursor and registers use the same unsigned word size. -/
abbrev Word (limit : Nat) := Fin (limit+1)
abbrev Cells (n limit : Nat) := Fin n → Word limit

variable {n limit : Nat}

def inc (i : Word limit) : Option (Word limit) :=
  if h : i.val < limit then some ⟨i.val+1,by omega⟩ else none

def agrees (cells : Cells n limit) (bank : Bank) := ∀ i : Fin n, (cells i).val = bank i.val

def load (cells : Cells n limit) (boundary : Word limit) : Source → Option (Word limit)
  | .unset => some 0
  | .boundary => some boundary
  | .old i => if h : i < n then some (cells ⟨i,h⟩) else none

/-- Resolve every RHS against the original array, including for swaps.
    The byte step supplies the incremented cursor, EOF supplies length + 1. -/
def assign (old : Cells n limit) (boundary : Word limit) : MovesProof.Writes →
    Option (Cells n limit)
  | [] => some old
  | (i,v) :: rest => do
    if i < n then
      let x ← load old boundary v
      let cells ← assign old boundary rest
      return fun j => if i = j.val then x else cells j
    else none

def answer (cells : Cells n limit) (stop : Word limit) (r : Row) : Option Output := do
  return (r.winner,← r.values.mapM (fun v => (load cells stop v).map Fin.val))

variable {cells : Cells n limit} {bank : Bank} {pos : Nat} {boundary : Word limit}

theorem load_ok (eq : agrees cells bank) (exactPos : boundary.val = pos+1)
    {v : Source} (ok : fits n v) :
    ∃ x, load cells boundary v = some x ∧ x.val = TDFA.read bank pos v := by
  cases v with
  | old i =>
    simp only [fits,decide_eq_true_eq] at ok
    exact ⟨cells ⟨i,ok⟩,by simp [load,ok],eq _⟩
  | boundary => exact ⟨_,rfl,exactPos⟩
  | unset => exact ⟨_,rfl,rfl⟩

theorem assign_ok (eq : agrees cells bank) (exactPos : boundary.val = pos+1)
    (ws : MovesProof.Writes) (safe : Safe n ws) :
    ∃ out, assign cells boundary ws = some out ∧ agrees out (MovesProof.execute ws bank pos) := by
  induction ws with
  | nil => exact ⟨_,rfl,eq⟩
  | cons x xs ih =>
    obtain ⟨i,v⟩ := x
    obtain ⟨idx,src⟩ := safe.2 _ List.mem_cons_self
    obtain ⟨out,hit,matchOut⟩ := ih ⟨(List.pairwise_cons.mp safe.1).2,
      fun y hy => safe.2 _ (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨w,h,val⟩ := load_ok eq exactPos src
    change i < n at idx
    simp only [assign,idx,↓reduceIte,h,hit,Option.bind_eq_bind,Option.bind_some,pure]
    refine ⟨_,rfl,?_⟩
    intro j
    by_cases same : i = j.val
    · simp [MovesProof.execute,MovesProof.value,same,val]
    · simpa [MovesProof.execute,MovesProof.value,same] using matchOut j

theorem answer_ok (eq : agrees cells bank) (exactPos : boundary.val = pos+1)
    (r : Row) (safe : Reads n r.values) :
    answer cells boundary r = some (finish r bank pos) := by
  have go (xs : List Source) (ok : Reads n xs) :
      xs.mapM (fun v => (load cells boundary v).map Fin.val) =
        some (xs.map (TDFA.read bank pos)) := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      obtain ⟨w,h,val⟩ := load_ok eq exactPos (ok v List.mem_cons_self)
      simp [List.mapM_cons,h,val,ih (fun x hx => ok _ (List.mem_cons_of_mem _ hx))]
  simp [answer,go _ safe,finish]

theorem cursor {i stop : Word limit} {remaining : Nat}
    (endPos : stop.val = i.val + (remaining+1) + 1) :
    ∃ j, inc i = some j ∧ j.val = i.val+1 ∧ stop.val = j.val + remaining + 1 := by
  have room : i.val < limit := by omega
  exact ⟨⟨i.val+1,by omega⟩,by simp [inc,room],rfl,by simp; omega⟩

def table (t : PackedProof.Table) (s : Nat) (cells : Cells n limit) (i stop : Word limit) :
    Path.Bytes → Option Output
  | [] => (t.endRow s).bind (answer cells stop)
  | b::bs =>
    if s < t.count then do
      let (dest,cmd) ← t.byte s b
      let j ← inc i
      let updated ← assign cells j (writes cmd)
      table t dest updated j stop bs
    else (t.result s).bind (answer cells stop)

variable {i stop : Word limit}

theorem table_ok (eq : agrees cells bank) {t : PackedProof.Table} {s : Nat} {path : Path.Bytes}
    (endPos : stop.val = i.val + path.length + 1) (safe : tableSafe n t s path) :
    table t s cells i stop path = PackedProof.run t s bank i.val path := by
  induction path generalizing s cells bank i with
  | nil =>
    obtain ⟨r,hit,read⟩ := safe
    simp only [List.length_nil,Nat.add_zero] at endPos
    simp [table,PackedProof.run,hit,answer_ok eq endPos r read]
  | cons b bs ih =>
    rw [tableSafe] at safe
    rw [table,PackedProof.run]
    split
    · rename_i inside
      simp only [inside,↓reduceIte] at safe
      obtain ⟨dest,cmd,hit,valid,more⟩ := safe
      obtain ⟨j,step,idx,room⟩ := cursor (remaining := bs.length) endPos
      obtain ⟨out,wrote,matchOut⟩ := assign_ok eq idx _ valid
      rw [BranchProof.transfer] at matchOut
      simp only [hit,step,Option.bind_eq_bind,Option.bind_some,wrote,ih matchOut room more,idx]
    · rename_i outside
      simp only [outside,↓reduceIte] at safe
      obtain ⟨r,hit,read⟩ := safe
      simp only [hit,Option.bind_some,answer_ok eq endPos r read,Option.map_some]

def run (p : Program) (body : Body) (cells : Cells p.size limit) (i stop : Word limit)
    (path : Path.Bytes) : Option Output :=
  match resolve p body with
  | none | some .again | some (.jump _) => none
  | some (.table addr) => p.table.bind fun t => table t addr cells i stop path
  | some (.done r) => answer cells stop (PackedText.row r)
  | some (.test loops r arms) =>
    match path with
    | [] => answer cells stop (PackedText.row r)
    | b::bs => do
      let j ← inc i
      let (ws,next) := pick b.toNat arms
      if !loops && repeats next then none
      else
        let updated ← assign cells j ws
        run p (advance (.test loops r arms) next) updated j stop bs

theorem run_ok {p : Program} {body : Body} {path : Path.Bytes} {cells : Cells p.size limit}
    (eq : agrees cells bank) (endPos : stop.val = i.val + path.length + 1)
    (safe : checked p body path) :
    run p body cells i stop path = eval p body bank i.val path := by
  induction path generalizing body cells bank i with
  | nil =>
    rw [checked] at safe
    rw [run,eval]
    split <;> simp_all only
    · obtain ⟨t,hit,ok⟩ := safe
      simp [hit,table_ok eq endPos ok]
    · exact answer_ok eq endPos _ safe
    · exact answer_ok eq endPos _ safe
  | cons b bs ih =>
    rw [checked] at safe
    rw [run,eval]
    split <;> simp_all only
    · obtain ⟨t,hit,ok⟩ := safe
      simp [hit,table_ok eq endPos ok]
    · exact answer_ok eq endPos _ safe
    · obtain ⟨_,valid,more⟩ := safe
      obtain ⟨j,step,idx,room⟩ := cursor (remaining := bs.length) endPos
      obtain ⟨out,wrote,matchOut⟩ := assign_ok eq idx _ valid
      rw [endPos] at room
      simp only [step,Bool.false_eq_true,↓reduceIte,wrote,Option.bind_eq_bind,Option.bind_some,
        ih matchOut room more,idx]

/-- Compute the EOF operand once. Early terminal shortcuts still refer
    to the full slice, even when the cursor has a nonempty suffix. -/
def execute (limit : Nat) (p : Program) (path : Path.Bytes) : Option Output :=
  if h : path.length ≤ limit then do
    let last ← inc (⟨path.length,by omega⟩ : Word limit)
    run p p.entry (fun _ => 0) 0 last path
  else none

theorem execute_ok {p : Program} {path : Path.Bytes} (room : path.length < limit)
    (safe : checked p p.entry path) :
    execute limit p path = eval p p.entry (fun _ => 0) 0 path := by
  let stop : Word limit := ⟨path.length+1,by omega⟩
  have start : agrees (n := p.size) (limit := limit) (fun _ => 0) (fun _ => 0) := fun _ => rfl
  have last : stop.val = (0 : Word limit).val + path.length + 1 := by simp [stop]
  simp only [execute,room.le,↓reduceDIte,inc,room,Option.bind_eq_bind,Option.bind_some]
  exact run_ok start last safe

open Aeneas Aeneas.Std in
/-- Choosing the Rust word bound instead of the smallest sufficient bound yields identical raw
    register outputs. A Rust byte slice is at most isize::MAX bytes. -/
theorem usize {p : Program} {path : Path.Bytes} (safe : checked p p.entry path)
    (slice : path.length ≤ Usize.max / 2) :
    execute Usize.max p path = execute (path.length+1) p path := by
  have large := (1#usize).bv.isLt
  change (1#usize).val < 2 ^ System.Platform.numBits at large
  rw [show (1#usize).val = 1 from rfl] at large
  have room : path.length < Usize.max := by
    simp [Usize.max,Usize.numBits] at slice ⊢
    omega
  rw [execute_ok room safe,execute_ok (Nat.lt_succ_self _) safe]

theorem selection {m : Nat} {rules : Routing.Rules m} {g h : Machine}
    {L : Type} {code : Code L} {t : PackedProof.Table} {a : NativeProof.Mixed code t}
    {program : Program} {link : Nat → L → Prop} {groups : Array Nat}
    (build : TaggedProof.Build rules g) (steps : ReductionProof.Reduces g h)
    (layout : Layout code h) (valid : wellFormed groups h) (cap : Capacity h program.size)
    (labels : Labels a program link) (entry : Ready a program link code.entry program.entry)
    {path : Path.Bytes} (canonical : Path.Canonical path) (room : path.length < limit) :
    (execute limit program path).bind (decode m path.length) =
      some (Routing.select rules path) := by
  have safe := branch valid cap layout labels entry (Path.canonical_of_success canonical).2.2
  rw [execute_ok room safe,simulate labels entry]
  exact NativeProof.selection build steps layout a canonical

end GateStudy.FiniteProof
#print axioms GateStudy.FiniteProof.assign_ok
#print axioms GateStudy.FiniteProof.table_ok
#print axioms GateStudy.FiniteProof.run_ok
#print axioms GateStudy.FiniteProof.cursor
#print axioms GateStudy.FiniteProof.execute_ok
#print axioms GateStudy.FiniteProof.usize
#print axioms GateStudy.FiniteProof.selection
