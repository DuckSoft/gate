import Emit.BucketProof
import Emit.TransferProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.PlainEmitProof GateStudy.PlainLayoutProof
open GateStudy.PrepareProof GateStudy.BucketProof GateStudy.GroupProof GateStudy.RowCells
open GateStudy.selectors.native GateStudy.WalkVec
namespace GateStudy.CollectProof

variable {rows : TargetProof.States} {flags : Slice Bool} {os : Vec Usize} {s : String}
    {row : state.State} {d : Dict} {q : Usize}

abbrev alphabet := List.range' 0 128

theorem mapped (hit : rows.val[q.val]? = some row) (run : groups row = .ok d) :
    Stored d (fun k => dest rows q (UInt8.ofNat k)) alphabet := by
  let key := fun k => dest rows q (UInt8.ofNat k)
  have same (k : Nat) (mem : k ∈ alphabet) : key k = target row k := by
    have lt : k < 256 := by simp [alphabet] at mem; omega
    simp [key,dest,BucketProof.target,hit,Nat.mod_eq_of_lt lt]
  have map : alphabet.map key = alphabet.map (target row) := List.map_congr_left same
  intro k
  obtain ⟨v,read,eq,mem⟩ := grouped run k
  refine ⟨v,read,eq.trans ?_,?_⟩
  · apply List.filter_congr
    intro n hn
    rw [← same n hn]
  · change _ ↔ k ∈ alphabet.map key
    rw [map];exact mem

/-- The standard map iterator visits every entry once after removal
    of the default target. Its order and the heuristic used to choose
    that target do not affect matching. -/
structure Iteration (row : state.State) (b : NativeProof.Block Instruction) (render : Usize → Instruction)
    where
  map : Dict
  run : groups row = .ok map
  omitted : Usize
  keys : List Usize
  unique : keys.Nodup
  enumerate : ∀ k, k ∈ keys ↔ k ≠ omitted ∧ ∃ v, map k = .ok (some v)
  fallback : b.fallback.1 = render omitted
  arms : List.Forall₂ (fun k (x : NativeProof.Arm Instruction) =>
    (∃ v, map k = .ok (some v) ∧ x.keys.val = v.val) ∧ x.action.1 = render k) keys b.arms

def gather (hit : rows.val[q.val]? = some row)
    {b : NativeProof.Block Instruction} {render : Usize → Instruction}
    (it : Iteration row b render) :
    Grouped 0 128 b Prod.fst (fun k => dest rows q (UInt8.ofNat k)) render where
  fallback := it.omitted
  keys := it.keys
  unique := it.unique
  defaultArm := it.fallback
  entries k := by
    obtain ⟨v,read,_,mem⟩ := mapped hit it.run k
    rw [it.enumerate,← mem,read]
    cases v <;> simp
  rows := by
    apply List.Forall₂.imp _ it.arms
    intro k x h
    obtain ⟨⟨v,read,same⟩,action⟩ := h
    obtain ⟨u,look,eq,_⟩ := mapped hit it.run k
    rw [read] at look
    have e : some v = u := by simpa using look
    subst u
    exact ⟨by rw [NativeProof.labels,same];exact eq,action⟩

noncomputable def Scans (p : Prepared rows flags os s) (blocks : Blocks) :=
  ∀ (q : Usize) r, rows.val[q.val]? = some r → Visit p.layout PlainEmitProof.view rows q →
    Iteration r (blocks q.val) (jump p.layout)

noncomputable def grouping {p : Prepared rows flags os s} {blocks : Blocks} (scans : Scans p blocks) :
    Grouping p blocks := fun q r read visit => gather read (scans q r read visit)

end GateStudy.CollectProof
#print axioms GateStudy.CollectProof.grouping
