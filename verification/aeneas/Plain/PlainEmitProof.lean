import Frontend.LiveSetProof
import Tagged.NativeProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.ControlProof GateStudy.TDFA
namespace GateStudy.PlainEmitProof

/-- A terminal cell is tagged by adding the high bit. Route IDs start
    at zero, with an extra one in the cell to leave zero for a miss. -/
inductive Instruction where
  | block (id : Nat)
  | table (index : Nat)
  | done (answer : Option Nat)

structure Program where
  entry : Instruction
  block : Nat → NativeProof.Block Instruction
  answer : Nat → Option Nat
  data : List Nat
  classes : List UInt8
  width : Nat
  tag : Nat

def result (n : Nat) : Option Nat := if n = 0 then none else some (n-1)

def next (a : Program) (b : UInt8) : Instruction → Option Instruction
  | .done out => some (.done out)
  | .block id =>
    let arm := a.block id
    some (NativeProof.choose b.toNat arm.fallback arm.arms).1
  | .table row => do
    let col ← a.classes[b.toNat]?
    let x ← a.data[row + col.toNat]?
    return if a.tag ≤ x then .done (result (x-a.tag)) else .table x

def eof (a : Program) : Instruction → Option (Option Nat)
  | .done out => some out
  | .block id => some (a.answer id)
  | .table row => a.data[row + a.width]?.map result

def run (a : Program) (l : Instruction) : Path.Bytes → Option (Option Nat)
  | [] => eof a l
  | b :: bs =>
    match l with
    | .done out => some out
    | _ => (next a b l).bind fun target => run a target bs

theorem advance (a : Program) (l : Instruction) (b : UInt8) (bs : Path.Bytes) :
    run a l (b :: bs) = (next a b l).bind (fun t => run a t bs) := by
  cases l with
  | done out => cases bs <;> rfl
  | _ => rfl

variable {S : Type} {v : View S (Option U32)} {rows : Slice S} {a : Program}

/-- A location can have multiple spellings, such as an inbound tagged
    terminal and its ordinary table row. Only local edges are related. -/
structure Layout (v : View S (Option U32)) (rows : Slice S) (a : Program) where
  denotes : Usize → Instruction → Prop
  entry : denotes 0#usize a.entry
  output : ∀ (q : Usize) l r, denotes q l → rows.val[q.val]? = some r →
    eof a l = some ((v.output r).map UScalar.val)
  step : ∀ (q : Usize) l r, denotes q l → rows.val[q.val]? = some r →
    ∀ b, Path.graphic b → ∃ t, next a b l = some t ∧ denotes (v.edge r (column 0 b)).1 t

theorem follow (h : Layout v rows a) (p : Path.Bytes) (valid : p.all Path.graphic)
    (q : Usize) (l : Instruction) (atRow : h.denotes q l)
    {ops out} (path : trace v rows q (p.map (column 0)) = some (ops,out)) :
    run a l p = some (out.map UScalar.val) := by
  induction p generalizing q l ops with
  | nil =>
    simp only [List.map_nil,trace,Option.map_eq_some_iff] at path
    obtain ⟨r,read,e⟩ := path
    rw [run,h.output _ _ _ atRow read,(Prod.mk.inj e).2]
  | cons b bs ih =>
    obtain ⟨hb,tail⟩ := Bool.and_eq_true_iff.mp valid
    simp only [List.map_cons,trace,Option.bind_eq_bind,Option.bind_eq_some_iff] at path
    obtain ⟨r,read,⟨rest,y⟩,more,_,_⟩ := path
    obtain ⟨t,step,link⟩ := h.step _ _ _ atRow read b hb
    rw [advance,step]
    exact ih tail _ _ link more

def select (n : Nat) (a : Program) (p : Path.Bytes) : Option (Routing.Selection n) :=
  (run a a.entry p).bind fun y => decode n p.length (y,[])

variable {n : Nat} {rules : Routing.Rules n}

/-- The three plain graphs all use the extracted Rust State layout.
    MachineRow::edge reads one successor and emits program ID zero.
    The default lies outside the 128-column domain of the checker. -/
def view : View state.State (Option U32) where
  output r := r.winner
  edge r i := ((r.next.val[i.val]?).getD 0#usize,0#usize)

structure Build (rules : Routing.Rules n) where
  raw : Slice state.State
  graph : Slice state.State
  locations : Slice state.State
  merge : Slice Usize
  project : Slice Usize
  construction : RouteProof.Construction rules
  layout : DfaProof.Layout construction.input view raw
  minimize : simulation.check (reader 128#usize view view) raw graph merge = .ok true
  mode : LiveSetProof.Plain rules view graph
  partition : simulation.check (reader 128#usize view view) locations graph project = .ok true

theorem selection (build : Build rules)
    (emitted : Layout view build.locations a) {p : Path.Bytes} (valid : Path.Canonical p) :
    select n a p = some (Routing.select rules p) := by
  have h := PlainProof.partitioned build.layout build.minimize build.mode.info build.partition valid
  have answers := (DfaProof.checked (base := 0) (by decide) build.partition).mpr
    (DfaProof.minimized build.layout build.minimize)
  obtain ⟨ops,out,path,_⟩ := answers p valid
  have same := follow emitted p (Path.canonical_of_success valid).2.2
    _ _ emitted.entry path
  simp only [select,PlainProof.select,path,same,Option.bind_some] at h ⊢
  exact h

#print axioms advance
#print axioms follow
#print axioms selection
end GateStudy.PlainEmitProof
