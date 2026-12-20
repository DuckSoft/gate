import Emit.FiniteProof
import Emit.SourceProof
import Contract.Metadata
import Plain.PlacementProof

open GateStudy.Spec GateStudy.Spec.IAP GateStudy.Contract
namespace GateStudy.DecisionProof

inductive Selector where
  | captured (program : BranchProof.Program)
  | native (code : SourceProof.Source)
  | plain (program : PlainEmitProof.Program) (schedule : DispatchProof.Schedule PlainEmitProof.Instruction)
  | tagged {L : Type} {code : HandoffProof.Code L} {t : PackedProof.Table}
      (program : NativeProof.Mixed code t) (schedule : DispatchProof.Schedule L)

variable {n m : Nat} {α : Type} {rules : Routing.Rules n}

def Selector.run (p : Path.Bytes) (n : Nat) : Selector → Option (Routing.Selection n)
  | .captured program =>
    (FiniteProof.execute (p.length + 1) program p).bind (TDFA.decode n p.length)
  | .native code =>
    (SourceProof.execute code code.entry p).bind fun y => TDFA.decode n p.length (y,[])
  | .plain a s =>
    (DispatchProof.run (PlacementProof.plain a) s () p).bind fun y => TDFA.decode n p.length (y,[])
  | .tagged a s =>
    (DispatchProof.run (PlacementProof.tagged a) s ((fun _ => 0),0) p).bind (TDFA.decode n p.length)

inductive Built (rules : Routing.Rules n) : Selector → Prop where
  | captured {L : Type} {code : HandoffProof.Code L} {t : PackedProof.Table}
      {a : NativeProof.Mixed code t} {program link} {g h : TDFA.Machine}
      (build : TaggedProof.Build rules g) (reduce : ReductionProof.Reduces g h)
      (layout : HandoffProof.Layout code h)
      {groups : Array Nat} (valid : TDFA.wellFormed groups h)
      (cap : RegisterProof.Capacity h program.size)
      (labels : BranchProof.Labels a program link)
      (entry : BranchProof.Ready a program link code.entry program.entry) :
      Built rules (.captured program)
  | native {a code} (build : PlainEmitProof.Build rules)
      (emission : PlainArrayProof.Emission PlainEmitProof.view build.locations a)
      (labels : SourceProof.Labels a code) (shape : SourceProof.Shape a code a.entry code.entry) :
      Built rules (.native code)
  | plain {a s} (build : PlainEmitProof.Build rules)
      (emission : PlainArrayProof.Emission PlainEmitProof.view build.locations a)
      (compiled : DispatchProof.Complete (PlacementProof.plain a) s) : Built rules (.plain a s)
  | tagged {L : Type} {code : HandoffProof.Code L} {t : PackedProof.Table}
      {a : NativeProof.Mixed code t} {s} {g h : TDFA.Machine}
      (build : TaggedProof.Build rules g) (reduce : ReductionProof.Reduces g h)
      (layout : HandoffProof.Layout code h)
      (compiled : DispatchProof.Complete (PlacementProof.tagged a) s) : Built rules (.tagged a s)

theorem selection {a : Selector} (build : Built rules a) {p : Path.Bytes}
    (valid : Path.Canonical p) : a.run p n = some (Routing.select rules p) := by
  cases build with
  | captured build reduce layout wf cap labels entry =>
    exact FiniteProof.selection build reduce layout wf cap labels entry valid (Nat.lt_succ_self _)
  | native build emission labels shape =>
    rw [Selector.run,SourceProof.simulate labels shape]
    exact PlainEmitProof.selection build (PlainLayoutProof.layout emission.compiled) valid
  | plain build emission compiled =>
    rw [Selector.run,PlacementProof.plain_entry _ compiled]
    exact PlainEmitProof.selection build (PlainLayoutProof.layout emission.compiled) valid
  | tagged build reduce layout compiled =>
    rw [Selector.run,PlacementProof.tagged_entry _ compiled]
    exact NativeProof.selection build reduce layout _ valid

open GateStudy.Contract.Metadata

abbrev PredicateFn := Nat → Nat → Policy.Snapshot → Option Bool

def check (f : PredicateFn) (ctx : Context n m) (b : Bindings n m α) :
    Access m → Option Decision
  | .unrestricted => some .allowed
  | .policy k =>
    match b.policies k with
    | .external => some (ctx.external k)
    | .oidc provider schema =>
      match ctx.identity schema with
      | .anonymous => some .unauthenticated
      | .unavailable => some .unavailable
      | .authenticated s =>
        if s.schema = schema then
          (f k.val provider s.slots).map fun ok => if ok then .allowed else .denied
        else some .denied

def serveWith (select : Path.Bytes → Option (Routing.Selection n)) (b : Bindings n m α) (guards : Fin n → Bool)
    (authorize : Access m → Option Decision)
    (raw : Path.Bytes) : Option (Outcome n α) := do
  let some p := Path.canon raw | return .invalidPath
  match ← select p with
  | .miss => return .miss
  | .invalid i => return .invalidCaptures i
  | .hit i spans =>
    if !guards i then return .blocked i
    let (access,action) := b.routes i
    let d ← authorize access
    return if d = .allowed then .permit i action spans else .refused i d

def serve (a : Selector) (b : Bindings n m α) (guards : Fin n → Bool)
    (authorize : Access m → Option Decision) (raw : Path.Bytes) : Option (Outcome n α) :=
  serveWith (fun p => a.run p n) b guards authorize raw

def request (a : Selector) (b : Bindings n m α) (f : PredicateFn) (ctx : Context n m)
    (raw : Path.Bytes) : Option (Outcome n α) :=
  serve a b ctx.guards (check f ctx b) raw

variable {f : PredicateFn} {arms : List Native.Arm}

theorem access (site : Site n m α) (provider : Fin m → Nat) (ctx : Context n m)
    (total : ∀ i j s, f i j s = some (Native.run i j s arms)) (i : Fin n) :
    check f ctx (erase site provider) (site.routes i).access =
      some (checkAccess site ctx (Native.decision arms provider) i) := by
  unfold checkAccess
  cases ac : (site.routes i).access with
  | unrestricted => rfl
  | policy k =>
    simp only [check,erase]
    cases bk : site.policies k with
    | forwardAuth => rfl
    | oidc b =>
      cases who : ctx.identity b.client.schema with
      | anonymous | unavailable => simp [who,Native.decision,authorizeWith]
      | authenticated s =>
        by_cases same : s.schema = b.client.schema <;>
          simp [who,Native.decision,authorizeWith,same,total]

theorem dispatch_correct {site : Site n m α} {a : Selector}
    (build : Built site.rules a) (provider : Fin m → Nat)
    (total : ∀ i j s, f i j s = some (Native.run i j s arms))
    (ctx : Context n m) (raw p : Path.Bytes) (path : Path.canon raw = some p) :
    request a (erase site provider) f ctx raw =
      some (dispatch site ctx (Native.decision arms provider) (Routing.select site.rules p)) := by
  have eq := selection build (Path.canonical_of_success path).1
  simp only [request,serve,serveWith,path,eq,Option.bind_eq_bind,Option.bind_some]
  cases Routing.select site.rules p with
  | miss | invalid => rfl
  | hit i xs =>
    cases guard : ctx.guards i <;>
      simp [guard,dispatch,show (erase site provider).routes i =
        ((site.routes i).access,(site.routes i).action) from rfl,
        access site provider ctx total i]

/-- The decoder has no access to the input configuration. Missing hosts,
    tables and predicate results stay observable as failed execution. -/
structure Decoder (α Program : Type) where
  predicate : Program → PredicateFn
  selector : Program → Nat → Option Selector
  tables : Program → Option (Metadata.Tables α)

variable {Program Config : Type} {d : Input α} {read : ReadPattern}

def Decoder.bindings (r : Decoder α Program) (p : Program) (j n m : Nat) :=
  (r.tables p).bind fun t => Metadata.decode t j n m

def execution (r : Decoder α Program) : Execution α Program where
  predicate := r.predicate
  selector program j n p := (r.selector program j).bind (Selector.run p n)
  request program j n m ctx raw :=
    match r.selector program j, r.bindings program j n m with
    | some a, some b => request a b (r.predicate program) ctx raw
    | _, _ => none

/-- Local generator and metadata obligations. No input path, claim
    snapshot, route result or access decision occurs in the premises. -/
def Linked (r : Decoder α Program) (wf : NixValid d) (ok : PatternsDefined read d)
    (program : Program) : Prop :=
  r.tables program = some (Metadata.render d) ∧
  ∀ j : HostId d, let site := meaning wf ok j
    ∃ a, r.selector program j.val = some a ∧ Built site.rules a

theorem correct {r : Decoder α Program} {wf : NixValid d} {ok : PatternsDefined read d}
    {program : Program} (link : Linked r wf ok program)
    (policy : PredicateCorrect (execution r) wf program) : Correct (execution r) wf ok program := by
  refine ⟨policy,?_⟩
  intro j
  obtain ⟨a,entry,built⟩ := link.2 j
  have bindings : r.bindings program j.val (routeCount d j) d.policies.length =
      some (erase (meaning wf ok j) (provider wf)) := by
    rw [Decoder.bindings,link.1,Option.bind_some]
    exact Metadata.decode_render wf ok j
  constructor
  · intro p valid
    simp only [execution,entry,Option.bind_some]
    exact selection built valid
  · intro ctx raw
    simp only [execution,entry,bindings]
    cases path : Path.canon raw with
    | none => simp [request,serve,serveWith,decidePath,path]
    | some p =>
      rw [dispatch_correct (f := r.predicate program) (site := meaning wf ok j) built (provider wf)
        (arms := generate wf) policy ctx raw p path,generate_dispatch wf ok j ctx raw p path]

/-- Reduction of the universal compiler goal to the remaining builder
    obligations and the semantics of the Rust policy subset. -/
theorem compiler (project : Config → Input α) (read : ReadPattern)
    (env : EmitterProof.Environment Config Program) (r : Decoder α Program)
    (backend : EmitterProof.RustMatch env.rustc (execution r))
    (lowering : ∀ config files program
        (accepted : RustAccepted project (EmitterProof.build project env) config files program),
      ∃ ok : PatternsDefined read (project config), Linked r accepted.nix ok program) :
    CodegenCorrect project read (EmitterProof.build project env) (execution r) := by
  intro config files program accepted
  obtain ⟨ok,link⟩ := lowering config files program accepted
  exact ⟨ok,correct link
    (EmitterProof.iap_correct project env (execution r) backend config files program accepted)⟩

#print axioms GateStudy.Contract.Metadata.decode_render
#print axioms selection
#print axioms access
#print axioms dispatch_correct
#print axioms correct
#print axioms compiler
end GateStudy.DecisionProof
