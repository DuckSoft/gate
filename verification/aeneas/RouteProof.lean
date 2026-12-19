import EmitterProof
import PruningProof
import TDFA.Selection

open Aeneas Aeneas.Std
open GateStudy.Contract GateStudy.Spec GateStudy.Spec.IAP
open GateStudy.PriorityProof GateStudy.PruningProof

namespace GateStudy.RouteProof

/-- Interface still owed by NFA construction and the closure worklist.
    It describes the language of each rule separately, before pruning.
    Neither the winning ID nor any capture span is supplied. -/
structure Boundary (N : Type) {n : Nat} (rules : Routing.Rules n) (p : Path.Bytes) where
  view : View N
  full : Nodes N
  kept : Nodes N
  eof : N → N → Prop
  path : Reachable view full kept
  finish : End view full eof
  row : Fin n → priority.Predicate
  slot : Fin n → Usize
  raw : ∀ i, Routing.eligible rules p i ↔ wins view (image eof full) (slot i)
  marks : Marks
  reads : ∀ i, visible marks (row i) ↔ wins view (image eof kept) (slot i)
  rows : Slice priority.Predicate
  ids : List (Fin n)
  layout : rows.val = ids.map row
  original : ∀ i, (row i).id.val = i.val
  ordered : ids.Pairwise (earlier rules)
  covers : ∀ i, i ∈ ids
  indices : ids.map (fun i => (slot i).val) = List.range' 0 ids.length

variable {N : Type} {n : Nat} {rules : Routing.Rules n} {p : Path.Bytes}

/-- The extracted Rust priority scan composed with the implicit symbolic
    machine. This is an intermediate decision, before Rust source emission. -/
def choose (input : Boundary N rules p) (initial : TDFA.Bank) :
    Result (Option (Routing.Selection n)) := do
  let out ← priority.winner member input.rows input.marks
  Result.ok (TDFA.Ordered.decideWinner rules initial p (out.map (fun i => i.val)))

theorem selection (input : Boundary N rules p) (initial : TDFA.Bank) :
    choose input initial = .ok (some (Routing.select rules p)) := by
  obtain ⟨out,scan,win⟩ := pruned_winner rules p input.marks input.row input.slot
    input.path input.finish input.raw input.reads input.rows input.ids input.layout
    input.original input.ordered input.covers input.indices
  simp only [choose,scan,bind_ok,TDFA.Ordered.decide_correct rules initial p _ win]

variable {α Config Program : Type} {project : Config → Input α}
  {env : EmitterProof.Environment Config Program} {config : Config} {files : Files} {program : Program}

/-- Combine the routing intermediate result with the policy file of the
    same accepted build. This does not assume that selectors.rs implements
    the implicit machine, and makes no claim yet about that file. -/
theorem request (accepted : RustAccepted project (EmitterProof.build project env) config files program)
    {read : ReadPattern} (ok : PatternsDefined read (project config))
    (j : HostId (project config))
    (ctx : Context (routeCount (project config) j) (project config).policies.length)
    (raw : Path.Bytes) (path : Path.canon raw = some p)
    (input : Boundary N (meaning accepted.nix ok j).rules p) (initial : TDFA.Bank) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    let site := meaning accepted.nix ok j
    let native : NativeDecision (project config).policies.length :=
      fun k => authorizeWith (fun _ s =>
        (Predicate.run k.val (provider accepted.nix k) s.slots
          (Predicate.code accepted.nix)).getD false)
    (do
      let choice ← choose input initial
      pure (choice.map (dispatch site ctx native))) =
      Result.ok (some (decidePath site ctx raw)) := by
  obtain ⟨file,decision⟩ := EmitterProof.request accepted ok j ctx raw p path
  refine ⟨file,?_⟩
  dsimp only
  rw [selection]
  simp only [bind_ok, Option.map_some]
  rw [decision]
  rfl

end GateStudy.RouteProof

#print axioms GateStudy.RouteProof.selection
#print axioms GateStudy.RouteProof.request
