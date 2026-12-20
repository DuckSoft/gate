import Compose.StreamLink
import Compose.ReaderIds

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.Spec.IAP GateStudy.Contract
open GateStudy.Contract.Metadata GateStudy.DecisionProof GateStudy.FilesProof
namespace GateStudy.ReaderDecision

inductive Login where
  | anonymous
  | unavailable
  | authenticated (schema : Schema) (snapshot : reader.Snapshot)

inductive Represents : Login → Identity → Prop where
  | anonymous : Represents .anonymous .anonymous
  | unavailable : Represents .unavailable .unavailable
  | authenticated {s : Session} {r : reader.Snapshot}
      (slots : ReaderProof.project r = s.slots) :
      Represents (.authenticated s.schema r) (.authenticated s)

variable {α Config Program : Type} {n m : Nat}

structure Inputs (n m : Nat) where
  guards : Fin n → Bool
  external : Fin m → Decision
  identity : Schema → Login

structure Matches (input : Inputs n m) (ctx : Context n m) : Prop where
  guards : input.guards = ctx.guards
  external : input.external = ctx.external
  identity : ∀ schema, Represents (input.identity schema) (ctx.identity schema)

/-- The source interpreter can fail to parse or to construct a Rust
    argument. These failures are distinct from negative access decisions. -/
def predicate (file : ByteArray) (id provider : Nat) (snapshot : reader.Snapshot) : Option Bool :=
  match (UScalar.tryMk .Usize id).match, (UScalar.tryMk .Usize provider).match with
  | .ok i,.ok j => match (Runtime.run file i j snapshot).match with
    | .ok (value,_) => value
    | _ => none
  | _,_ => none

def authorize (file : ByteArray) (input : Inputs n m) (b : Bindings n m α) :
    Access m → Option Decision
  | .unrestricted => some .allowed
  | .policy k =>
    match b.policies k with
    | .external => some (input.external k)
    | .oidc client schema =>
      match input.identity schema with
      | .anonymous => some .unauthenticated
      | .unavailable => some .unavailable
      | .authenticated actual snapshot =>
        if actual = schema then
          (predicate file k.val client snapshot).map fun hit => if hit then .allowed else .denied
        else some .denied

def interpret (site : SiteReader α) (files : Files) (host : Nat) (input : Inputs n m)
    (raw : Path.Bytes) : Option (Outcome n α) :=
  match (decoder site).selector files host, (decoder site).bindings files host n m with
  | some a,some b => serve a b input.guards (authorize files.policies input b) raw
  | _,_ => none

variable {proj : Config → Input α} {env : EmitterProof.Environment Config Program}
  {config : Config} {files : Files} {program : Program}
  {patterns : ReadPattern} {site : SiteReader α}

theorem policy (h : RustAccepted proj (EmitterProof.build proj env) config files program)
    (id client : Usize) (s : reader.Snapshot) :
    predicate files.policies id.val client.val s =
      EmitterProof.evaluate files.policies id.val client.val (ReaderProof.project s) := by
  rw [predicate,Invoke.castId,Invoke.castId,EmitterProof.accepted_bytes h]
  simp [Runtime.accepted h]

theorem access (h : RustAccepted proj (EmitterProof.build proj env) config files program)
    {ok : PatternsDefined patterns (proj config)} (j : HostId (proj config))
    {ctx : Context (routeCount (proj config) j) (proj config).policies.length}
    {input} (matchInputs : Matches input ctx) :
    let b := erase (meaning h.nix ok j) (provider h.nix)
    authorize files.policies input b = check (EmitterProof.evaluate files.policies) ctx b := by
  funext ac
  cases ac with
  | unrestricted => rfl
  | policy k =>
    simp only [authorize,check,erase,meaning]
    cases bk : backend h.nix k with
    | forwardAuth => simp [matchInputs.external]
    | oidc b =>
      obtain ⟨id,client,key,cid⟩ := ReaderIds.native h k bk
      dsimp only
      have rep := matchInputs.identity b.client.schema
      generalize input.identity b.client.schema = l at rep ⊢
      generalize ctx.identity b.client.schema = who at rep ⊢
      cases rep with
      | anonymous | unavailable => rfl
      | @authenticated s r slots =>
        have eq := policy h id client r
        rw [key,cid,slots] at eq
        simp only [eq]

theorem request (h : RustAccepted proj (EmitterProof.build proj env) config files program)
    {ok : PatternsDefined patterns (proj config)} (g : Traces site h.nix ok files)
    (j : HostId (proj config))
    {ctx : Context (routeCount (proj config) j) (proj config).policies.length}
    {input} (matchInputs : Matches input ctx) (raw : Path.Bytes) :
    interpret site files j.val input raw = some (decidePath (meaning h.nix ok j) ctx raw) := by
  have link := FilesProof.linked g
  obtain ⟨a,entry,_⟩ := link.2 j
  have bindings : (decoder site).bindings files j.val (routeCount (proj config) j)
      (proj config).policies.length = some (erase (meaning h.nix ok j) (provider h.nix)) := by
    rw [Decoder.bindings,link.1,Option.bind_some]
    exact Metadata.decode_render h.nix ok j
  have sourceResult := ((FilesProof.correct h g).2 j).2 ctx raw
  simp only [execution,entry,bindings,DecisionProof.request] at sourceResult
  simp only [interpret,entry,bindings,matchInputs.guards,access h (ok := ok) j matchInputs]
  exact sourceResult

/-- A single lowering premise for the generator. The same decoded host
    and policies serve all request bytes and all represented identities. -/
theorem compiler (proj : Config → Input α) (patterns : ReadPattern)
    (env : EmitterProof.Environment Config Program) (site : SiteReader α)
    (trace : ∀ c f p (h : RustAccepted proj (EmitterProof.build proj env) c f p),
      ∃ ok : PatternsDefined patterns (proj c), Nonempty (StreamLink.BuildTrace site h.nix ok f)) :
    ∀ c f p (h : RustAccepted proj (EmitterProof.build proj env) c f p),
      ∃ ok : PatternsDefined patterns (proj c), ∀ j : HostId (proj c),
        ∀ (ctx : Context (routeCount (proj c) j) (proj c).policies.length) input,
        Matches input ctx → ∀ raw, interpret site f j.val input raw =
          some (decidePath (meaning h.nix ok j) ctx raw) := by
  intro c f p h
  obtain ⟨ok,⟨g⟩⟩ := StreamLink.lowering proj patterns env site trace c f p h
  exact ⟨ok,fun j _ _ rep raw => request h g j rep raw⟩

end GateStudy.ReaderDecision
#print axioms GateStudy.ReaderDecision.policy
#print axioms GateStudy.ReaderDecision.access
#print axioms GateStudy.ReaderDecision.request
#print axioms GateStudy.ReaderDecision.compiler
