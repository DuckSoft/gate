import Tagged.TaggedProof
import Tagged.ProjectionProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.TDFA
open GateStudy.ProjectionProof
namespace GateStudy.ReductionProof

/-- Row identities are unchanged during compaction and sharing. Every
    outgoing register program passes the Rust projection check. -/
structure Project (g h : Machine) where
  layout : Nat → Layout
  root : 0 < g.size
  initial : Related (layout 0) (fun _ => 0) (fun _ => 0)
  winner : ∀ q, q < g.size → (row g q).winner = (row h q).winner
  finish : ∀ q, q < g.size → ∃ left right : List moves.Source,
    (row g q).values = left.map MovesProof.decode ∧
    (row h q).values = right.map MovesProof.decode ∧
    List.Forall₂ (fun x y => moves.rename (layout q) x = .ok y) left right
  cell : ∀ q, q < g.size → ∀ k, k < 94 →
    let a := edge g q k
    let b := edge h q k
    a.target < g.size ∧ a.target = b.target ∧
      ∃ old new : Program, a.moves = old.val.map MovesProof.decode ∧
        b.moves = new.val.map MovesProof.decode ∧
        moves.projection (layout q) (layout a.target) old new = .ok true

variable {g h : Machine}

private theorem apply_op {e : Edge} {op : Program}
    (eq : e.moves = op.val.map MovesProof.decode) (bank : Bank) (pos : Nat) :
    transfer e bank pos = update op bank pos := by
  funext i
  simp only [transfer,move,eq,update]

private theorem project_path (f : Project g h) (q : Nat) (valid : q < g.size)
    (a b : Bank) (rel : Related (f.layout q) a b) (pos : Nat) (p : Path.Bytes)
    (ok : p.all Path.graphic) :
    runFrom g q a pos p = runFrom h q b pos p := by
  induction p generalizing a b pos q with
  | nil =>
    obtain ⟨left,right,x,y,rename⟩ := f.finish q valid
    have eq := finish_correct rel pos [] (by trivial) left right rename
    simp only [runFrom,finish,f.winner q valid,x,y,List.map_map]
    exact Prod.ext rfl (by simpa [ProjectionProof.run,Function.comp_def] using eq)
  | cons c cs ih =>
    obtain ⟨graphic,tail⟩ := Bool.and_eq_true_iff.mp ok
    have bound : c.toNat - 33 < 94 := by
      simp [Path.graphic, UInt8.le_iff_toNat_le] at graphic
      omega
    obtain ⟨lt,target,old,new,x,y,pass⟩ := f.cell q valid _ bound
    rw [runFrom,runFrom,← target,apply_op x,apply_op y]
    exact ih _ lt _ _ (projection_correct pass rel pos) _ tail

theorem Project.preserves (f : Project g h) (p : Path.Bytes) (ok : p.all Path.graphic) :
    TDFA.run g p = TDFA.run h p :=
  project_path f 0 f.root _ _ f.initial 0 p ok


open GateStudy.ControlProof
abbrev Finish := Nat × Option Nat × List Source
abbrev Pool := Usize → List Source

/-- Both graphs use the same program pool. The control comparison sees
    the register count, winner, ordered EOF operands and edge program IDs. -/
structure Shared {S : Type} (v : View S Finish) (rows : Slice S)
    (pool : Pool) (g : Machine) : Prop where
  finish : ∀ (q : Usize) a, rows.val[q.val]? = some a →
    v.output a = ((row g q.val).count,(row g q.val).winner,(row g q.val).values)
  cell : ∀ (q : Usize) a, rows.val[q.val]? = some a → ∀ k : Usize, k.val < 94 →
    let e := edge g q.val k.val
    let cmd := v.edge a k
    e.target = cmd.1.val ∧ e.moves = pool cmd.2

def execute (pool : Pool) (out : Finish) (bank : Bank) (pos : Nat) :
    List Usize → Output
  | [] => (out.2.1, out.2.2.map (read bank pos))
  | op :: ops => execute pool out (transfer ⟨0,pool op⟩ bank pos) (pos+1) ops

variable {S T : Type} {v : View S Finish} {w : View T Finish}
  {src : Slice S} {dst : Slice T} {pool : Pool} {m : Slice Usize}

private theorem interpret (l : Shared v src pool g) (q : Usize) (bank : Bank) (pos : Nat)
    (p : Path.Bytes) (valid : p.all Path.graphic) (ops : List Usize) (out : Finish)
    (h : trace v src q (p.map (column 33)) = some (ops,out)) :
    runFrom g q.val bank pos p = execute pool out bank pos ops := by
  induction p generalizing q bank pos ops with
  | nil =>
    cases cell : src.val[q.val]? <;> simp [trace,cell] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [execute,runFrom,finish,l.finish q _ cell]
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
      have step := l.cell q a cell _ bound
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
          obtain ⟨rfl,rfl⟩ := h
          have update : transfer (edge g q.val (b.toNat - 33)) bank pos =
              transfer ⟨0,pool op⟩ bank pos := by
            funext i
            simp [transfer,move,step.2]
          rw [runFrom,execute,step.1,update]
          exact ih next _ _ valid.2 tail rest

theorem quotient (left : Shared v src pool g) (right : Shared w dst pool h)
    (pass : simulation.check (reader 94#usize v w) src dst m = .ok true)
    {p : Path.Bytes} (ok : Path.Canonical p) : TDFA.run g p = TDFA.run h p := by
  obtain ⟨_,⟨ops,out⟩,a,b⟩ := canonical _ v w pass 33 (by decide) ok
  have graphic := (Path.canonical_of_success ok).2.2
  exact (interpret left 0#usize _ 0 p graphic ops out a).trans
    (interpret right 0#usize _ 0 p graphic ops out b).symm


/-- Compact, optionally share registers, optionally collapse control
    states. Any finite sequence of these checked steps is sound. -/
inductive Reduces : Machine → Machine → Prop where
  | same (g : Machine) : Reduces g g
  | registers {g h : Machine} (f : Project g h) : Reduces g h
  | control {g h : Machine} {S T : Type} {v : View S Finish} {w : View T Finish}
      {src : Slice S} {dst : Slice T} {pool : Pool} {m : Slice Usize}
      (left : Shared v src pool g) (right : Shared w dst pool h)
      (pass : simulation.check (reader 94#usize v w) src dst m = .ok true) : Reduces g h
  | trans {g h k : Machine} (first : Reduces g h) (second : Reduces h k) : Reduces g k

theorem Reduces.preserves (steps : Reduces g h) {p : Path.Bytes} (valid : Path.Canonical p) :
    TDFA.run g p = TDFA.run h p := by
  induction steps with
  | same => rfl
  | registers f => exact f.preserves p (Path.canonical_of_success valid).2.2
  | control l r pass => exact quotient l r pass valid
  | trans _ _ first second => exact first.trans second

open Aeneas.Std.WP
variable {n : Nat} {rules : Routing.Rules n}

def lowered (h : Machine) (bound : MovesProof.Bounded h) (p : Path.Bytes) :=
  MovesProof.runFrom h (MovesProof.compile h bound) 0 (fun _ => 0) 0 p

theorem selection (build : TaggedProof.Build rules g) (steps : Reduces g h)
    (bound : MovesProof.Bounded h) {p : Path.Bytes} (valid : Path.Canonical p) :
    spec (lowered h bound p) fun out =>
      decode n p.length out = some (Routing.select rules p) := by
  apply spec_mono (MovesProof.every_path h bound 0 (fun _ => 0) 0 p)
  intro out eq
  change out = TDFA.run h p at eq
  rw [eq,← steps.preserves valid]
  exact build.select valid

open GateStudy.Contract GateStudy.Spec.IAP
variable {α Config Program : Type} {project : Config → Input α}
  {env : EmitterProof.Environment Config Program} {config : Config} {files : Files} {program : Program}

/-- The emitted policy file and the sparse register assignments are
    connected here. Rendering selectors.rs remains a separate obligation. -/
theorem request (accepted : RustAccepted project (EmitterProof.build project env) config files program)
    {read : ReadPattern} (ok : PatternsDefined read (project config))
    (j : HostId (project config))
    (build : TaggedProof.Build (meaning accepted.nix ok j).rules g)
    (steps : Reduces g h) (bound : MovesProof.Bounded h)
    (ctx : Context (routeCount (project config) j) (project config).policies.length)
    {p : Path.Bytes} (raw : Path.Bytes) (path : Path.canon raw = some p) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    let site := meaning accepted.nix ok j
    let native : NativeDecision (project config).policies.length :=
      fun k => authorizeWith (fun _ s =>
        (Predicate.run k.val (provider accepted.nix k) s.slots
          (Predicate.code accepted.nix)).getD false)
    spec (lowered h bound p) fun out =>
      (decode (routeCount (project config) j) p.length out).map (dispatch site ctx native) =
        some (decidePath site ctx raw) := by
  obtain ⟨file,decision⟩ := EmitterProof.request accepted ok j ctx raw p path
  refine ⟨file,?_⟩
  apply spec_mono (selection build steps bound (Path.canonical_of_success path).1)
  intro out eq
  rw [eq]
  exact congrArg some decision

#print axioms Project.preserves
#print axioms quotient
#print axioms Reduces.preserves
#print axioms selection
#print axioms request
end GateStudy.ReductionProof
