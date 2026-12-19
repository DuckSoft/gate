import DfaProof
import TDFA.Pairing

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.ControlProof GateStudy.DfaProof
open GateStudy.TDFA GateStudy.TDFA.Tracking
namespace GateStudy.TaggedProof

variable {n : Nat} {rules : Routing.Rules n} {S T : Type}
  {v : View S (Option U32)} {w : View T (Option U32)}
  {src : Slice S} {dst : Slice T} {m : Slice Usize} {g : Machine}

/-- The tagged projection reads the same row numbers, destinations and
    winners as the materialized graph. It does not read any operands. -/
structure Layout (v : View S (Option U32)) (src : Slice S) (g : Machine) : Prop where
  winner : ∀ (q : Usize) a, src.val[q.val]? = some a →
    (row g q.val).winner = (v.output a).map (fun i => i.val)
  step : ∀ (q : Usize) a, src.val[q.val]? = some a → ∀ k : Usize, k.val < 94 →
    (edge g q.val k.val).target = (v.edge a k).1.val

private theorem follow (l : Layout v src g) (q : Usize) (bank : Bank) (pos : Nat)
    (p : Path.Bytes) (valid : p.all Path.graphic)
    (ops : List Usize) (out : Option U32)
    (h : trace v src q (p.map (column 33)) = some (ops,out)) :
    (runFrom g q.val bank pos p).1 = out.map (fun i => i.val) := by
  induction p generalizing q bank pos ops with
  | nil =>
    cases cell : src.val[q.val]? <;> simp [trace,cell] at h
    obtain ⟨_,rfl⟩ := h
    exact l.winner q _ cell
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    simp only [List.map_cons,trace] at h
    cases cell : src.val[q.val]? with
    | none => simp [cell] at h
    | some a =>
      have bound : (column 33 b).val < 94 := by
        have hb := valid.1
        simp [Path.graphic, UInt8.le_iff_toNat_le] at hb
        simp [column]; omega
      have step := l.step q a cell _ bound
      cases dest : v.edge a (column 33 b) with
      | mk next op =>
        rw [dest] at step
        simp [column] at step
        simp only [cell,Option.bind_eq_bind,Option.bind,dest] at h
        cases rest : trace v src next (bs.map (column 33)) with
        | none => simp [rest] at h
        | some pair =>
          obtain ⟨tail,y⟩ := pair
          simp [rest] at h
          obtain ⟨_,rfl⟩ := h
          rw [runFrom]
          simp only [step]
          exact ih next _ _ valid.2 tail rest

theorem materialized (l : Layout v src g) (correct : Answers rules 33 v src)
    (empty : EmptyAt g none) (labels : ∀ i, Labelled g i.val (rules i).matcher)
    {p : Path.Bytes} (valid : Path.Canonical p) (paired : Paired rules p) :
    decode n p.length (run g p) = some (Routing.select rules p) := by
  have graphic := (Path.canonical_of_success valid).2.2
  obtain ⟨ops,out,h,wins⟩ := correct p valid
  exact represented (represents graphic paired empty labels
    ((follow l 0#usize (fun _ => 0) 0 p graphic ops out h).trans wins))


/-- Both successful production map checks now supply the winner needed
    by the local capture trackers. No per-input certificate is used. -/
theorem from_subset {A : Type} {plain : View A (Option U32)}
    {rows : Slice A} {reduction : Slice Usize} {input : RouteProof.Boundary rules}
    (layout : DfaProof.Layout input plain rows)
    (minimize : simulation.check (reader 128#usize plain w) rows dst reduction = .ok true)
    (project : simulation.check (reader 94#usize v (graphicView w)) src dst m = .ok true)
    (tagged : Layout v src g) (empty : EmptyAt g none)
    (labels : ∀ i, Labelled g i.val (rules i).matcher)
    {p : Path.Bytes} (valid : Path.Canonical p) (paired : Paired rules p) :
    decode n p.length (run g p) = some (Routing.select rules p) :=
  materialized tagged (projected (minimized layout minimize) project) empty labels valid paired

/-- A single set of build-stage obligations for a whole host. In
    particular neither a path nor its expected result indexes this type. -/
structure Build (rules : Routing.Rules n) (g : Machine) where
  Raw : Type
  Plain : Type
  Tagged : Type
  input : RouteProof.Boundary rules
  raw : View Raw (Option U32)
  plain : View Plain (Option U32)
  tagged : View Tagged (Option U32)
  rows : Slice Raw
  reduced : Slice Plain
  tracked : Slice Tagged
  reduction : Slice Usize
  projection : Slice Usize
  layout : DfaProof.Layout input raw rows
  minimize : simulation.check (reader 128#usize raw plain) rows reduced reduction = .ok true
  project : simulation.check (reader 94#usize tagged (graphicView plain))
    tracked reduced projection = .ok true
  link : Layout tagged tracked g
  empty : EmptyAt g none
  labels : ∀ i, Labelled g i.val (rules i).matcher
  pairs : ∀ i, Pairing.Declared (rules i).matcher

theorem Build.select (b : Build rules g) {p : Path.Bytes} (valid : Path.Canonical p) :
    decode n p.length (run g p) = some (Routing.select rules p) :=
  from_subset b.layout b.minimize b.project b.link b.empty b.labels valid (Pairing.paired b.pairs p)

open GateStudy.Contract GateStudy.Spec.IAP
variable {α Config Program : Type} {project : Config → Input α}
  {env : EmitterProof.Environment Config Program} {config : Config} {files : Files} {program : Program}

theorem request (accepted : RustAccepted project (EmitterProof.build project env) config files program)
    {read : ReadPattern} (ok : PatternsDefined read (project config))
    (j : HostId (project config))
    (build : Build (meaning accepted.nix ok j).rules g)
    (ctx : Context (routeCount (project config) j) (project config).policies.length)
    {p : Path.Bytes} (raw : Path.Bytes) (path : Path.canon raw = some p) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    let site := meaning accepted.nix ok j
    let native : NativeDecision (project config).policies.length :=
      fun k => authorizeWith (fun _ s =>
        (Predicate.run k.val (provider accepted.nix k) s.slots
          (Predicate.code accepted.nix)).getD false)
    (decode (routeCount (project config) j) p.length (run g p)).map (dispatch site ctx native) =
      some (decidePath site ctx raw) := by
  obtain ⟨file,decision⟩ := EmitterProof.request accepted ok j ctx raw p path
  refine ⟨file,?_⟩
  dsimp only
  rw [build.select (Path.canonical_of_success path).1]
  exact congrArg some decision

#print axioms materialized
#print axioms from_subset
#print axioms Build.select
#print axioms request
end GateStudy.TaggedProof
