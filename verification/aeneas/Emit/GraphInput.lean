import Emit.GraphProof
import Shared.PlanGroups

open Aeneas Aeneas.Std GateStudy.GraphProof GateStudy.Loops
namespace GateStudy.GraphInput

/-- The check sees the dereferenced operation slices, never Arc identities. -/
abbrev Storage := Slice (Slice moves.Source)

def ops (pool : Storage) : Pool := fun id =>
  (pool.val[id.val]?.map (fun op => op.val)).getD []

def lookup : Lookup Storage where
  FnMutInst := ⟨⟨fun p i => p.index_usize i⟩, fun p i => do
    let op ← p.index_usize i
    Result.ok (op,p)⟩
  call p i := p.index_usize i

theorem programs (p : Storage) : Programs lookup p (ops p) := by
  intro id op read
  change p.index_usize id = .ok op at read
  simp [ops, read_inv read]

def size : Option generator.plans.Template → Usize
  | none => 0#usize
  | some t => t.groups.slice.len

def count (plans : PlanGroups.Table) (id : U32) : Result Usize := do
  let entry ← plans.index_usize (UScalar.cast .Usize id)
  Result.ok (size entry)

def arity : Arity PlanGroups.Table where
  FnMutInst := ⟨⟨count⟩,fun p i => do
    let n ← count p i
    Result.ok (n,p)⟩
  call := count

def lengths (plans : PlanGroups.Table) :=
  (plans.val.map (fun entry => (PlanGroups.groups entry).length)).toArray

theorem sizes (p : PlanGroups.Table) : Plans arity p (lengths p) := by
  intro id n read
  change count p id = .ok n at read
  unfold count at read
  obtain ⟨entry,found,ret⟩ := bind_inv read
  simp at ret
  subst n
  have cell := read_inv found
  have cast : (UScalar.cast .Usize id).val = id.val := by scalar_tac
  rw [cast] at cell
  cases entry <;> simp [lengths,cell,PlanGroups.groups,size]
  rfl

inductive Checked (plans : PlanGroups.Table) : TDFA.Machine → Prop where
  | passed {rows : Slice moves.graph.Row} {pool : Storage}
      (run : moves.graph.check lookup arity rows pool plans = .ok true) :
      Checked plans (machine (ops pool) rows)

theorem Checked.valid {plans : PlanGroups.Table} {g : TDFA.Machine} (h : Checked plans g) :
    TDFA.wellFormed (lengths plans) g := by
  cases h with
  | passed run => exact validated (programs _) (sizes _) run

#print axioms programs
#print axioms sizes
#print axioms Checked.valid
end GateStudy.GraphInput
