import RegisterProof

open GateStudy.Spec GateStudy.TDFA GateStudy.HandoffProof GateStudy.BranchProof
open GateStudy.RegisterProof
namespace GateStudy.FiniteProof

abbrev Cells (n : Nat) := Fin n → Nat

variable {n : Nat}

def agrees (cells : Cells n) (bank : Bank) := ∀ i : Fin n, cells i = bank i.val

def load (cells : Cells n) (pos : Nat) : Source → Option Nat
  | .unset => some 0
  | .boundary => some (pos+1)
  | .old i => if h : i < n then some (cells ⟨i,h⟩) else none

/-- Resolve every RHS against the original array, including for swaps.
    A write to an absent cell stops the operation. -/
def assign (old : Cells n) (pos : Nat) : MovesProof.Writes → Option (Cells n)
  | [] => some old
  | (i,v) :: rest => do
    if i < n then
      let x ← load old pos v
      let cells ← assign old pos rest
      return fun j => if i = j.val then x else cells j
    else none

def answer (cells : Cells n) (pos : Nat) (r : Row) : Option Output := do
  return (r.winner,← r.values.mapM (load cells pos))

variable {cells : Cells n} {bank : Bank} {pos : Nat}

theorem load_ok (eq : agrees cells bank) {v : Source} (ok : fits n v) :
    load cells pos v = some (TDFA.read bank pos v) := by
  cases v with
  | old i =>
    simp only [fits,decide_eq_true_eq] at ok
    simp [load,ok,eq _,TDFA.read]
  | _ => rfl

theorem assign_ok (eq : agrees cells bank) (ws : MovesProof.Writes) (safe : Safe n ws) :
    ∃ out, assign cells pos ws = some out ∧ agrees out (MovesProof.execute ws bank pos) := by
  induction ws with
  | nil => exact ⟨_,rfl,eq⟩
  | cons x xs ih =>
    obtain ⟨i,v⟩ := x
    obtain ⟨idx,src⟩ := safe.2 _ List.mem_cons_self
    obtain ⟨out,hit,matchOut⟩ := ih ⟨(List.pairwise_cons.mp safe.1).2,
      fun y hy => safe.2 _ (List.mem_cons_of_mem _ hy)⟩
    change i < n at idx
    simp only [assign,idx,↓reduceIte,load_ok eq src,hit,Option.bind_eq_bind,Option.bind_some,pure]
    refine ⟨_,rfl,?_⟩
    intro j
    by_cases same : i = j.val
    · simp [MovesProof.execute,MovesProof.value,same]
    · simpa [MovesProof.execute,MovesProof.value,same] using matchOut j

theorem answer_ok (eq : agrees cells bank) (r : Row) (safe : Reads n r.values) :
    answer cells pos r = some (finish r bank pos) := by
  have go (xs : List Source) (ok : Reads n xs) :
      xs.mapM (load cells pos) = some (xs.map (TDFA.read bank pos)) := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      simp [List.mapM_cons,load_ok eq (ok v List.mem_cons_self),
        ih (fun x hx => ok _ (List.mem_cons_of_mem _ hx))]
  simp [answer,go _ safe,finish]

def table (t : PackedProof.Table) (s : Nat) (cells : Cells n) (pos : Nat) :
    Path.Bytes → Option Output
  | [] => (t.endRow s).bind (answer cells pos)
  | b::bs =>
    if s < t.count then do
      let (dest,cmd) ← t.byte s b
      let updated ← assign cells pos (writes cmd)
      table t dest updated (pos+1) bs
    else (t.result s).bind (answer cells (pos + (b::bs).length))

theorem table_ok (eq : agrees cells bank) {t : PackedProof.Table} {s : Nat} {path : Path.Bytes}
    (safe : tableSafe n t s path) :
    table t s cells pos path = PackedProof.run t s bank pos path := by
  induction path generalizing s cells bank pos with
  | nil =>
    obtain ⟨r,hit,read⟩ := safe
    simp [table,PackedProof.run,hit,answer_ok eq r read]
  | cons b bs ih =>
    rw [tableSafe] at safe
    rw [table,PackedProof.run]
    split
    · rename_i inside
      simp only [inside,↓reduceIte] at safe
      obtain ⟨dest,cmd,hit,valid,more⟩ := safe
      obtain ⟨out,wrote,matchOut⟩ := assign_ok (pos := pos) eq _ valid
      rw [BranchProof.transfer] at matchOut
      simp only [hit,Option.bind_eq_bind,Option.bind_some,wrote]
      exact ih matchOut more
    · rename_i outside
      simp only [outside,↓reduceIte] at safe
      obtain ⟨r,hit,read⟩ := safe
      simp [hit,answer_ok eq r read]

def run (p : Program) (body : Body) (cells : Cells p.size) (pos : Nat) (path : Path.Bytes) :
    Option Output :=
  match resolve p body with
  | none | some .again | some (.jump _) => none
  | some (.table addr) => p.table.bind fun t => table t addr cells pos path
  | some (.done r) => answer cells (pos + path.length) (PackedText.row r)
  | some (.test loops r arms) =>
    match path with
    | [] => answer cells pos (PackedText.row r)
    | b::bs => do
      let (ws,next) := pick b.toNat arms
      if !loops && repeats next then none
      else
        let updated ← assign cells pos ws
        run p (advance (.test loops r arms) next) updated (pos+1) bs

theorem run_ok {p : Program} {body : Body} {path : Path.Bytes} {cells : Cells p.size}
    (eq : agrees cells bank) (safe : checked p body path) :
    run p body cells pos path = eval p body bank pos path := by
  induction path generalizing body cells bank pos with
  | nil =>
    rw [checked] at safe
    rw [run,eval]
    split <;> simp_all only
    · obtain ⟨t,hit,ok⟩ := safe
      simp [hit,table_ok eq ok]
    · exact answer_ok eq _ safe
    · exact answer_ok eq _ safe
  | cons b bs ih =>
    rw [checked] at safe
    rw [run,eval]
    split <;> simp_all only
    · obtain ⟨t,hit,ok⟩ := safe
      simp [hit,table_ok eq ok]
    · exact answer_ok eq _ safe
    · obtain ⟨_,valid,more⟩ := safe
      obtain ⟨out,wrote,matchOut⟩ := assign_ok (pos := pos) eq _ valid
      simp only [Bool.false_eq_true,↓reduceIte,wrote,Option.bind_eq_bind,Option.bind_some]
      exact ih matchOut more

theorem selection {m : Nat} {rules : Routing.Rules m} {g h : Machine}
    {L : Type} {code : Code L} {t : PackedProof.Table} {a : NativeProof.Mixed code t}
    {program : Program} {link : Nat → L → Prop} {groups : Array Nat}
    (build : TaggedProof.Build rules g) (steps : ReductionProof.Reduces g h)
    (layout : Layout code h) (valid : wellFormed groups h) (cap : Capacity h program.size)
    (labels : Labels a program link) (entry : Ready a program link code.entry program.entry)
    {path : Path.Bytes} (canonical : Path.Canonical path) :
    (run program program.entry (fun _ => 0) 0 path).bind (decode m path.length) =
      some (Routing.select rules path) := by
  have safe := branch valid cap layout labels entry (Path.canonical_of_success canonical).2.2
  have start : agrees (n := program.size) (fun _ => 0) (fun _ => 0) := fun _ => rfl
  rw [run_ok start safe,simulate labels entry]
  exact NativeProof.selection build steps layout a canonical

end GateStudy.FiniteProof
#print axioms GateStudy.FiniteProof.assign_ok
#print axioms GateStudy.FiniteProof.table_ok
#print axioms GateStudy.FiniteProof.run_ok
#print axioms GateStudy.FiniteProof.selection
