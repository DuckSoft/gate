import Compose.Producer

open Aeneas Aeneas.Std GateStudy.Contract GateStudy.Spec GateStudy.DecisionProof
open GateStudy.FilesProof GateStudy.ReaderDecision
namespace GateStudy.MachineRequest

variable {α Config Program H C R : Type} {n m : Nat}

/-- A physical selector input must fit in a Rust byte slice after
    canonicalization. Invalid paths need no selector input. -/
def fits (raw : Path.Bytes) :=
  ∀ p, Path.canon raw = some p → p.length ≤ Usize.max / 2

def select (a : Selector) (n : Nat) (p : Path.Bytes) : Option (Routing.Selection n) :=
  match a with
  | .captured program => (FiniteProof.execute Usize.max program p).bind (TDFA.decode n p.length)
  | _ => a.run p n

theorem same {a : Selector} {rules : Routing.Rules n} (build : Built rules a)
    {p : Path.Bytes} (valid : Path.Canonical p) (size : p.length ≤ Usize.max / 2) :
    select a n p = a.run p n := by
  cases build with
  | captured _ _ layout wf cap labels entry =>
    have safe := RegisterProof.branch wf cap layout labels entry (Path.canonical_of_success valid).2.2
    simp only [select,Selector.run,FiniteProof.usize safe size]
  | native | plain | tagged => rfl

def run (site : SiteReader α) (files : Files) (host : Nat) (input : Inputs n m)
    (raw : Path.Bytes) : Option (Outcome n α) :=
  match (decoder site).selector files host, (decoder site).bindings files host n m with
  | some a,some b => serveWith (select a n) b input.guards (authorize files.policies input b) raw
  | _,_ => none

variable {site : SiteReader α} {driver : Producer.Driver Config Program H C R}
  {project : Config → Input α} {patterns : ReadPattern}

theorem requests (api : Producer.Local driver project patterns site)
    (c f p) (h : RustAccepted project (EmitterProof.build project (Producer.environment driver)) c f p) :
    ∃ ok : PatternsDefined patterns (project c), ∀ j : HostId (project c),
      ∀ (ctx : Context (routeCount (project c) j) (project c).policies.length)
        (size : SessionInput.fits ctx) raw, fits raw →
        run site f j.val (SessionInput.encode ctx size) raw =
          some (decidePath (meaning h.nix ok j) ctx raw) := by
  obtain ⟨ok,⟨tr⟩⟩ := Producer.lowering api c f p h
  refine ⟨ok,?_⟩
  intro j ctx size raw room
  rw [← ReaderDecision.request h tr j (SessionInput.matchesInput ctx size) raw]
  obtain ⟨a,entry,built⟩ := (FilesProof.linked tr).2 j
  unfold run interpret
  rw [entry]
  cases (decoder site).bindings f j.val (routeCount (project c) j) (project c).policies.length with
  | none => rfl
  | some b =>
    simp only [serve,serveWith]
    cases path : Path.canon raw with
    | none => rfl
    | some p =>
      have eq := same built (Path.canonical_of_success path).1 (room p path)
      simp only [eq]

theorem siteRequests {project : Config → Input Unit} {patterns : ReadPattern}
    (api : Producer.SiteLocal driver project patterns)
    (c f p) (h : RustAccepted project (EmitterProof.build project (Producer.environment driver)) c f p) :
    ∃ ok : PatternsDefined patterns (project c), ∀ j : HostId (project c),
      ∀ (ctx : Context (routeCount (project c) j) (project c).policies.length)
        (size : SessionInput.fits ctx) raw, fits raw →
        run SiteText.read f j.val (SessionInput.encode ctx size) raw =
          some (decidePath (meaning h.nix ok j) ctx raw) :=
  requests api.toLocal c f p h

theorem fullRequests {project : Config → Input Unit} {frontend : Pattern.Frontend}
    (api : Producer.FullLocal driver project frontend)
    (c f p) (h : RustAccepted project (EmitterProof.build project (Producer.environment driver)) c f p) :
    ∃ ok : PatternsDefined (Pattern.read frontend) (project c), ∀ j : HostId (project c),
      ∀ (ctx : Context (routeCount (project c) j) (project c).policies.length)
        (size : SessionInput.fits ctx) raw, fits raw →
        run SiteText.read f j.val (SessionInput.encode ctx size) raw =
          some (decidePath (meaning h.nix ok j) ctx raw) :=
  siteRequests api c f p h

#print axioms same
#print axioms requests
#print axioms siteRequests
#print axioms fullRequests
end GateStudy.MachineRequest
