import Frontend.TerminalProof
import Frontend.KeyProof
import Frontend.RoleProof
import Frontend.HostProof
import Frontend.RankProof
import Frontend.OwnerProof
import Frontend.LanguageProof
import IAP.EmitterProof
import Frontend.InternProof
import TDFA.Selection
open GateStudy.TableProof

open Aeneas Aeneas.Std
open GateStudy.Contract GateStudy.Spec GateStudy.Spec.IAP
open GateStudy.PriorityProof GateStudy.PruningProof GateStudy.SubsetProof

namespace GateStudy.RouteProof

/-- Canonical paths contain only graphic ASCII. -/
def columns (p : Path.Bytes) (h : Path.Canonical p) : List (Fin 128) :=
  p.attach.map fun b => ⟨b.val.toNat, by
    have graphic := List.all_eq_true.mp (Path.canonical_of_success h).2.2 b.val b.property
    simp [Path.graphic,UInt8.le_iff_toNat_le] at graphic
    omega⟩

/-- One finite table per host, independent of the requested path. -/
structure Boundary {n : Nat} (rules : Routing.Rules n) where
  graph : ClosureProof.Graph
  view : View Usize
  edges : Edges graph view
  size : Nat
  table : Table size
  build : InternProof.Construction graph view table
  terminal : Fin size → Nodes Usize
  finish : ∀ q, CloseRun graph (table.start q) true (table.active q) (terminal q)
  row : Fin n → priority.Predicate
  language : ∀ i, LanguageProof.RuleLayout graph (row i) (rules i)
  marks : Fin size → Marks
  reads : ∀ q v, marks q v = true ↔ terminal q v
  rows : Slice priority.Predicate
  layout : rows.val = (RankProof.ranked rules).map row
  original : ∀ i, (row i).id.val = i.val
  labels : OwnerProof.Layout view (RankProof.ranked rules) (RankProof.slot rules rows layout) row

variable {n : Nat} {rules : Routing.Rules n} {p : Path.Bytes}
/-- The recognition front end records the two projections of Nfa::add:
    adjacency construction and ownership writes. All three structural
    fields of Boundary follow independently of any path or DFA run. -/
structure Frontend (rules : Routing.Rules n) where
  root : AllocationProof.Adj
  start : alloc.vec.Vec ClosureProof.Arc
  one : root.val = [start]
  loop : start.val = [(NumberedProof.anyByte,0#usize)]
  nodes : AllocationProof.Adj
  owners : ActivityProof.Owners
  row : Fin n → priority.Predicate
  rows : Slice priority.Predicate
  order : KeyProof.Sorted rules
  rendered : rows.val = order.indices.map row
  original : ∀ i, (row i).id.val = i.val
  calls : HostProof.Compile rules row root (RankProof.ranked rules) nodes
  writes : MarkProof.Rows (RankProof.slot rules rows (rendered.trans (by rw [KeyProof.order order]))) row (RankProof.ranked rules) owners
  roles : RoleProof.Layout nodes.slice (ActivityProof.view owners)

theorem Frontend.layout (front : Frontend rules) :
    front.rows.val = (RankProof.ranked rules).map front.row := by
  rw [front.rendered, KeyProof.order front.order]

/-- The sorted EOF vector is a permutation of the closure queue.
    Model the standard library binary search by membership in this vector. -/
def Frontend.assemble (front : Frontend rules) {size : Nat} (table : Table size)
    (build : InternProof.Construction front.nodes.slice (ActivityProof.view front.owners) table)
    (terminal : Fin size → Nodes Usize)
    (finish : ∀ q, CloseRun front.nodes.slice (table.start q) true (table.active q) (terminal q))
    (eof : Fin size → List Usize)
    (perm : ∀ q, (eof q).Perm (finish q).queue.val) : Boundary rules where
  graph := front.nodes.slice
  view := ActivityProof.view front.owners
  edges := RoleProof.edges front.roles
    (TerminalProof.terminal front.one front.loop front.calls front.writes)
  size := size
  table := table
  build := build
  terminal := terminal
  finish := finish
  row := front.row
  language := HostProof.host front.one front.loop front.calls (RankProof.covers rules)
  marks := fun q v => decide (v ∈ eof q)
  reads := by
    intro q v
    rw [decide_eq_true_eq, ← (finish q).write]
    exact (perm q).mem_iff
  rows := front.rows
  layout := front.layout
  original := front.original
  labels := front.writes.layout

#print axioms GateStudy.RouteProof.Frontend.assemble


/-- Build evidence for either selector backend. The route language,
    sorted row order and ownership invariants are derived by assembly. -/
structure Construction (rules : Routing.Rules n) where
  front : Frontend rules
  size : Nat
  table : Table size
  build : InternProof.Construction front.nodes.slice (ActivityProof.view front.owners) table
  terminal : Fin size → Nodes Usize
  finish : ∀ q, CloseRun front.nodes.slice (table.start q) true (table.active q) (terminal q)
  eof : Fin size → List Usize
  perm : ∀ q, (eof q).Perm (finish q).queue.val

def Construction.input (c : Construction rules) : Boundary rules :=
  c.front.assemble c.table c.build c.terminal c.finish c.eof c.perm

#print axioms Construction.input

def Boundary.slot (b : Boundary rules) := RankProof.slot rules b.rows b.layout

theorem Boundary.accepts (input : Boundary rules) (i : Fin n) (q : Usize) :
    q = (input.row i).accept ↔ input.view.owner q = some (input.slot i) ∧ input.view.accept q :=
  (input.labels.endpoints (RankProof.covers rules) (RankProof.indices rules input.rows input.layout) i q).1

theorem Boundary.excludes (input : Boundary rules) (i : Fin n) (q : Usize) :
    q ∈ (input.row i).exclusions.val ↔ input.view.owner q = some (input.slot i) ∧ input.view.marker q :=
  (input.labels.endpoints (RankProof.covers rules) (RankProof.indices rules input.rows input.layout) i q).2

theorem bytes_columns (h : Path.Canonical p) : TrieProof.bytes (columns p h) = p := by
  simp [TrieProof.bytes,columns,Function.comp_def,TrieProof.char]

theorem Boundary.raw (input : Boundary rules) (path : Path.Bytes)
    (h : Path.Canonical path) (i : Fin n) :
    Routing.eligible rules path i ↔
      let bits := (columns path h).map mask
      wins input.view (image (eps input.graph bits.isEmpty true) (full input.graph bits)) (input.slot i) := by
  have eq := bytes_columns h
  have main := LanguageProof.eligible_iff (input.language i) (p := columns path h) (eq.symm ▸ h)
  rw [eq] at main
  unfold Routing.eligible
  rw [main]
  simp only [wins,blocked,has,List.isEmpty_map,TrieProof.finalAt,input.excludes]
  constructor
  · rintro ⟨yes,no⟩
    refine ⟨⟨_,yes,(input.accepts i _).mp rfl⟩,?_⟩
    rintro ⟨v,mem,owner,tag⟩
    exact no ⟨v,⟨owner,tag⟩,mem⟩
  · rintro ⟨⟨v,mem,owner,tag⟩,no⟩
    refine ⟨(input.accepts i v).mpr ⟨owner,tag⟩ ▸ mem,?_⟩
    rintro ⟨q,label,mem⟩
    exact no ⟨q,mem,label⟩

private theorem visible_iff (input : Boundary rules) (stateId : Fin input.size) (i : Fin n) :
    visible (input.marks stateId) (input.row i) ↔ wins input.view (input.terminal stateId) (input.slot i) := by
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
def choose (input : Boundary rules) (h : Path.Canonical p) (initial : TDFA.Bank) :
    Result (Option (Routing.Selection n)) := do
  let q := state input.table (columns p h)
  let out ← priority.winner member input.rows (input.marks q)
  Result.ok (TDFA.Ordered.decideWinner rules initial p (out.map (fun i => i.val)))

theorem scan_winner (input : Boundary rules) (h : Path.Canonical p) :
    ∃ out, priority.winner member input.rows (input.marks (state input.table (columns p h))) =
      .ok out ∧ out.map (fun i => i.val) = (Routing.winner rules p).map Fin.val := by
  let path := columns p h
  let q := state input.table path
  obtain ⟨start,run⟩ := input.build.walk path
  have finish : input.terminal q =
      image (eps input.graph (path.map mask).isEmpty true) (input.table.active q) := by
    rw [(input.finish q).exact_image, List.isEmpty_map, show input.table.start q = _ from start]
  obtain ⟨out,scan,win⟩ := pruned_winner rules p (input.marks q) input.row input.slot
    (reachable input.edges run) (SubsetProof.eof input.edges (path.map mask))
    (input.raw p h) (by intro i; rw [visible_iff,finish]) input.rows (RankProof.ranked rules) input.layout
    input.original (RankProof.ordered rules) (RankProof.covers rules) (RankProof.indices rules input.rows input.layout)
  unfold q path at scan
  exact ⟨out,scan,win⟩

theorem selection (input : Boundary rules) (h : Path.Canonical p) (initial : TDFA.Bank) :
    choose input h initial = .ok (some (Routing.select rules p)) := by
  obtain ⟨out,scan,win⟩ := scan_winner input h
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
    (input : Boundary (meaning accepted.nix ok j).rules) (initial : TDFA.Bank) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    let site := meaning accepted.nix ok j
    let native : NativeDecision (project config).policies.length :=
      fun k => authorizeWith (fun _ s =>
        (Predicate.run k.val (provider accepted.nix k) s.slots
          (Predicate.code accepted.nix)).getD false)
    (do
      let choice ← choose input (Path.canonical_of_success path).1 initial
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

#print axioms GateStudy.RouteProof.Boundary.raw
#print axioms GateStudy.RouteProof.selection
#print axioms GateStudy.RouteProof.request
