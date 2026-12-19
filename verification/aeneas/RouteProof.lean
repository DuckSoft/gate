import EmitterProof
import SubsetProof
import TDFA.Selection

open Aeneas Aeneas.Std
open GateStudy.Contract GateStudy.Spec GateStudy.Spec.IAP
open GateStudy.PriorityProof GateStudy.PruningProof GateStudy.SubsetProof

namespace GateStudy.RouteProof

def spellsPath (p : Path.Bytes) (bits : List U128) :=
  List.Forall₂ (fun (b : UInt8) (m : U128) => m.val = 2 ^ b.toNat) p bits

/-- The graph builder owes per-rule recognition and local edge invariants.
    The retained run records extracted worklist calls on this path. -/
structure Boundary {n : Nat} (rules : Routing.Rules n) (p : Path.Bytes) where
  graph : ClosureProof.Graph
  view : View Usize
  edges : Edges graph view
  bits : List U128
  spells : spellsPath p bits
  kept : Nodes Usize
  path : Run graph view bits kept
  terminal : Nodes Usize
  finish : CloseRun graph bits.isEmpty true kept terminal
  row : Fin n → priority.Predicate
  slot : Fin n → Usize
  raw : ∀ path bs, spellsPath path bs → ∀ i, Routing.eligible rules path i ↔
      wins view (image (eps graph bs.isEmpty true) (full graph bs)) (slot i)
  marks : Marks
  reads : ∀ q, marks q = true ↔ terminal q
  accepts : ∀ i q, q = (row i).accept ↔ view.owner q = some (slot i) ∧ view.accept q
  excludes : ∀ i q, q ∈ (row i).exclusions.val ↔ view.owner q = some (slot i) ∧ view.marker q
  rows : Slice priority.Predicate
  ids : List (Fin n)
  layout : rows.val = ids.map row
  original : ∀ i, (row i).id.val = i.val
  ordered : ids.Pairwise (earlier rules)
  covers : ∀ i, i ∈ ids
  indices : ids.map (fun i => (slot i).val) = List.range' 0 ids.length

variable {n : Nat} {rules : Routing.Rules n} {p : Path.Bytes}

private theorem visible_iff (input : Boundary rules p) (i : Fin n) :
    visible input.marks (input.row i) ↔ wins input.view input.terminal (input.slot i) := by
  simp only [visible,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    List.any_eq_true,input.reads,input.excludes,wins,blocked,has]
  constructor
  · rintro ⟨ok,absent⟩
    refine ⟨⟨_,ok,(input.accepts i _).mp rfl⟩,?_⟩
    rintro ⟨q,mem,owner,marker⟩
    exact absent ⟨q,⟨owner,marker⟩,mem⟩
  · rintro ⟨⟨q,mem,owner,accept⟩,absent⟩
    refine ⟨(input.accepts i q).mpr ⟨owner,accept⟩ ▸ mem,?_⟩
    rintro ⟨v,tag,active⟩
    exact absent ⟨v,active,tag⟩

/-- The extracted Rust priority scan composed with the implicit symbolic
    machine. This is an intermediate decision, before Rust source emission. -/
def choose (input : Boundary rules p) (initial : TDFA.Bank) :
    Result (Option (Routing.Selection n)) := do
  let out ← priority.winner member input.rows input.marks
  Result.ok (TDFA.Ordered.decideWinner rules initial p (out.map (fun i => i.val)))

theorem selection (input : Boundary rules p) (initial : TDFA.Bank) :
    choose input initial = .ok (some (Routing.select rules p)) := by
  obtain ⟨out,scan,win⟩ := pruned_winner rules p input.marks input.row input.slot
    (reachable input.edges input.path) (SubsetProof.eof input.edges input.bits)
    (input.raw p input.bits input.spells)
    (by intro i; rw [visible_iff, input.finish.exact_image]) input.rows input.ids input.layout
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
    (input : Boundary (meaning accepted.nix ok j).rules p) (initial : TDFA.Bank) :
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
