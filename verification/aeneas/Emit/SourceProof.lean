import Emit.TableText

open GateStudy.Spec GateStudy.PlainEmitProof
namespace GateStudy.SourceProof

/- Only constructs present in the generated plain selector. Inlined
    branches have no state IDs. A dispatcher label is an explicit jump. -/
mutual
inductive Body where
  | done (answer : Option Nat)
  | table (row : Nat)
  | jump (label : Nat)
  | branch (answer : Option Nat) (arms : Cases)
inductive Cases where
  | fallback (body : Body)
  | arm (keys : List Nat) (body : Body) (rest : Cases)
end

def pick (b : Nat) : Cases → Body
  | .fallback body => body
  | .arm keys body rest => if b ∈ keys then body else pick b rest

structure Source where
  table : Option TableText.Table
  blocks : List (Nat × Body)
  entry : Body

def lookup (s : Source) (label : Nat) := s.blocks.lookup label

def resolve (s : Source) : Body → Option Body
  | .jump i => lookup s i
  | expr => some expr

def empty : Program where
  entry := .table 0
  answer _ := none
  block _ := ⟨[],.done none,.skip⟩
  classes := []
  data := []
  width := 0
  tag := 0

def delegate (s : Source) (row : Nat) (p : Path.Bytes) :=
  s.table.bind fun t => run (TableText.install empty t) (.table row) p

/-- A jump resolves exactly once. A missing label or a label that
    immediately jumps again cannot silently accept a request. -/
def execute (s : Source) (expr : Body) (path : Path.Bytes) : Option (Option Nat) :=
  match resolve s expr with
  | none | some (.jump _) => none
  | some (.done answer) => some answer
  | some (.table row) => delegate s row path
  | some (.branch answer cases) =>
      match path with
      | [] => some answer
      | b::bs => execute s (pick b.toNat cases) bs

structure SameTable (a : Program) (t : TableText.Table) : Prop where
  classes : t.classes.map UInt8.ofNat = a.classes
  data : t.cells = a.data
  width : t.width = a.width
  tag : t.tag = a.tag

variable {s : Source} {a : Program} {t : TableText.Table}

theorem table_run (same : SameTable a t) (row : Nat) (p : Path.Bytes) :
    run (TableText.install empty t) (.table row) p = run a (.table row) p := by
  induction p generalizing row with
  | nil => simp [run,eof,TableText.install,same.width,same.data]
  | cons b bs ih =>
    simp only [run,next,TableText.install,same.classes,same.data,same.tag]
    cases a.classes[b.toNat]? with
    | none => rfl
    | some c =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases a.data[row+c.toNat]? with
      | none => rfl
      | some x =>
        simp only [Option.pure_def,Option.bind_some]
        split
        · cases bs <;> rfl
        · simpa only [TableText.install,same.classes,same.data,same.tag] using ih x

mutual
inductive Shape (a : Program) (s : Source) : Instruction → Body → Prop where
  | done (answer) : Shape a s (.done answer) (.done answer)
  | table (row) {t} (found : s.table = some t) (same : SameTable a t) :
      Shape a s (.table row) (.table row)
  | jump (id) (present : (lookup s id).isSome) : Shape a s (.block id) (.jump id)
  | branch (id) {cases} (arms : Arms a s (a.block id).fallback.1 (a.block id).arms cases) :
      Shape a s (.block id) (.branch (a.answer id) cases)
inductive Arms (a : Program) (s : Source) : Instruction →
    List (NativeProof.Arm Instruction) → Cases → Prop where
  | fallback {otherwise body} (action : Shape a s otherwise body) : Arms a s otherwise [] (.fallback body)
  | arm {otherwise} {x : NativeProof.Arm Instruction} {xs body cases}
      (action : Shape a s x.action.1 body) (tail : Arms a s otherwise xs cases) :
      Arms a s otherwise (x::xs) (.arm x.pattern body cases)
end

theorem pick_correct {f : Instruction × HandoffProof.Command} {arms cases}
    (h : Arms a s f.1 arms cases) (b : Nat) :
    Shape a s (NativeProof.choose b f arms).1 (pick b cases) := by
  induction arms generalizing cases with
  | nil =>
    cases h with
    | fallback branch => exact branch
  | cons x xs ih =>
    cases h with
    | arm head tail =>
      rw [NativeProof.choose,pick]
      by_cases matched : b ∈ x.pattern
      · rw [ite_eq_left matched,ite_eq_left matched]; exact head
      · rw [ite_eq_right matched,ite_eq_right matched]; exact ih tail

/-- Labels are read from the emitted function, including each duplicated
    block. No path or expected output is part of this obligation. -/
def Labels (a : Program) (s : Source) : Prop :=
  ∀ id expr, lookup s id = some expr → ∃ cases,
    expr = .branch (a.answer id) cases ∧ Arms a s (a.block id).fallback.1 (a.block id).arms cases

theorem simulate (labels : Labels a s) {l expr} (shape : Shape a s l expr) (p : Path.Bytes) :
    execute s expr p = run a l p := by
  induction p generalizing l expr with
  | nil =>
    cases shape with
    | done => rfl
    | table row found same =>
      simp only [execute,resolve,delegate,found,Option.bind_some,table_run same]
    | branch => rfl
    | jump id present =>
      obtain ⟨expr,hit⟩ := Option.isSome_iff_exists.mp present
      obtain ⟨cases,rfl,_⟩ := labels id expr hit
      rw [execute,resolve,hit]; rfl
  | cons b bs ih =>
    cases shape with
    | done => rfl
    | table row found same =>
      simp only [execute,resolve,delegate,found,Option.bind_some,table_run same]
    | branch id arms =>
      rw [execute]; simp only [resolve]
      exact ih (pick_correct (f := (a.block id).fallback) arms b.toNat)
    | jump id present =>
      obtain ⟨expr,hit⟩ := Option.isSome_iff_exists.mp present
      obtain ⟨cases,rfl,arms⟩ := labels id expr hit
      rw [execute,resolve,hit]
      exact ih (pick_correct (f := (a.block id).fallback) arms b.toNat)

end GateStudy.SourceProof
#print axioms GateStudy.SourceProof.simulate
