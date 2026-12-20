import Compose.SessionInput
import Contract.SiteText
import Contract.Pattern

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.Contract GateStudy.StreamProof
open GateStudy.FilesProof
namespace GateStudy.Producer

/-- Input of build.rs after compiling site.rs. These are inputs to the
    host compiler, not fragments of its output. -/
structure Batch (H C R : Type) where
  site : ByteArray
  hosts : Slice H
  compiler : C
  observer : R

structure Driver (Config Program H C R : Type) where
  prepare : Config → Except String (Batch H C R)
  compile : Compiler H C
  record : Record R
  rustc : Files → Except String Program

variable {α Config Program H C R : Type} (driver : Driver Config Program H C R)

def write (b : Batch H C R) : Result String := do
  let (src,table) ← selectors.stream ModuleProof.buffer driver.compile driver.record
    b.hosts "" "" b.compiler b.observer
  let view ← alloc.string.String.as_str table
  selectors.finish ModuleProof.buffer src view

def other (cfg : Config) : Except String (ByteArray × ByteArray) :=
  match driver.prepare cfg with
  | .error e => .error e
  | .ok b => match (write driver b).match with
    | .ok moduleText => .ok (b.site,moduleText.toUTF8)
    | _ => .error "selector emission failed"

def environment : EmitterProof.Environment Config Program := ⟨other driver,driver.rustc⟩

variable {driver} {project : Config → Input α} {config : Config}
    {files : Files} {program : Program} {site : SiteReader α} {patterns : ReadPattern}

theorem output (h : RustAccepted project (EmitterProof.build project (environment driver))
    config files program) :
    ∃ b text, driver.prepare config = .ok b ∧ write driver b = .ok text ∧
      files.site = b.site ∧ files.selectors = text.toUTF8 := by
  have gen := h.generated
  have pair : other driver config = .ok (files.site,files.selectors) := by
    cases x : other driver config with
    | error => simp [EmitterProof.build,environment,x] at gen
    | ok input =>
      simp only [EmitterProof.build,environment,x] at gen
      split at gen
      · contradiction
      · split at gen <;> try contradiction
        split at gen <;> try contradiction
        cases gen
        rfl
  unfold other at pair
  split at pair
  · contradiction
  · rename_i b ok
    split at pair
    · rename_i text hit
      exact ⟨b,text,ok,Result.match.isOk.mp hit,Prod.mk.inj (Except.ok.inj pair).symm⟩
    contradiction

/-- The callback contract refers to one host. It does not depend on
    successful compilation or even pattern validity on any other host. -/
def Compiled (patterns : ReadPattern) (host : Host α) (tagged : Bool) (body plans : String) :=
  ∃ defined : ∀ r ∈ host.routes, PatternDefined patterns r,
    SelectorText.Emitted (host.rules patterns defined) ⟨tagged,body,plans⟩

/-- Three independent inputs to the proof. A site projection, an
    interpretation of successfully compiled patterns and the local
    host compiler. None requires agreement on a request or supplies
    a selector module, dispatch order or byte range. -/
structure Local (driver : Driver Config Program H C R) (project : Config → Input α)
    (patterns : ReadPattern) (site : SiteReader α) : Prop where
  metadata : ∀ c b, NixValid (project c) → driver.prepare c = .ok b →
    site b.site = some (Metadata.render (project c))
  count : ∀ c b, NixValid (project c) → driver.prepare c = .ok b →
    b.hosts.val.length = (project c).hosts.length
  host : ∀ c b (wf : NixValid (project c)) (prep : driver.prepare c = .ok b)
    (j : HostId (project c)) (i : Usize), i.val = j.val → ∀ tagged body plans,
    driver.compile.call b.compiler (i,b.hosts.val[j.val]'(by
      rw [count c b wf prep]; exact j.isLt)) = .ok (tagged,body,plans) →
    Compiled patterns ((project c).hosts.get j) tagged body plans

theorem trace (api : Local driver project patterns site)
    (h : RustAccepted project (EmitterProof.build project (environment driver))
      config files program) :
    ∃ ok : PatternsDefined patterns (project config),
      Nonempty (StreamLink.BuildTrace site h.nix ok files) := by
  obtain ⟨b,text,prepared,run,same,written⟩ := output h
  unfold write at run
  obtain ⟨⟨src,table⟩,streamed,run⟩ := bind_inv run
  obtain ⟨view,borrowed,last⟩ := bind_inv run
  have count := api.count _ _ h.nix prepared
  have one := api.host _ _ h.nix prepared
  have ok : PatternsDefined patterns (project config) := by
    obtain ⟨hosts,_,⟨_,calls⟩,_⟩ := stream _ _ _ _ _ _ _ _ _ streamed borrowed last
    intro host mem
    obtain ⟨j,atHost,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨i,idx,call⟩ := calls j (by rw [count]; exact atHost)
    obtain ⟨defined,_⟩ := one ⟨j,atHost⟩ i (by simpa using idx) _ _ _ call
    exact defined
  refine ⟨ok,⟨⟨H,C,R,b.hosts,count,driver.compile,b.compiler,driver.record,b.observer,
    src,table,view,text,streamed,borrowed,last,written,?_,?_⟩⟩⟩
  · rw [same]
    exact api.metadata _ _ h.nix prepared
  · intro j i eq tag body plans call
    obtain ⟨_,emitted⟩ := one j i eq tag body plans call
    exact ⟨SelectorText.generated emitted,emitted⟩

theorem lowering (api : Local driver project patterns site) :
    Lowering project patterns (environment driver) site :=
  StreamLink.lowering _ _ _ _ (fun _ _ _ h => trace api h)

theorem source (api : Local driver project patterns site) :
    CodegenCorrect project patterns (retain (EmitterProof.build project (environment driver)))
      (DecisionProof.execution (decoder site)) :=
  FilesProof.source (lowering api)

theorem compiler {run : Execution α Program} (api : Local driver project patterns site)
    (backend : Implements site driver.rustc run) :
    CodegenCorrect project patterns (EmitterProof.build project (environment driver)) run :=
  FilesProof.compiler (lowering api) backend

theorem requests (api : Local driver project patterns site) :
    ∀ c f p (h : RustAccepted project (EmitterProof.build project (environment driver)) c f p),
      ∃ ok : PatternsDefined patterns (project c), ∀ j : HostId (project c),
        ∀ (ctx : Spec.Context (routeCount (project c) j) (project c).policies.length)
          (size : SessionInput.fits ctx) raw,
        ReaderDecision.interpret site f j.val (SessionInput.encode ctx size) raw =
          some (Spec.decidePath (meaning h.nix ok j) ctx raw) :=
  SessionInput.compiler project patterns _ site (fun _ _ _ h => trace api h)

theorem universal {exports : Config → Prop} {run : Execution α Program}
    (frontend : ∀ c, exports c → NixValid (project c))
    (api : Local driver project patterns site) (backend : Implements site driver.rustc run) :
    Universal exports project patterns (EmitterProof.build project (environment driver)) run :=
  combine frontend (compiler api backend)

/-- Concrete `site.rs` header obligation discharging the abstract `SiteReader`
    parameter via `Contract.SiteText.read` and `SiteText.roundtrip`. Any trailing
    Rust body `tail` (`POLICY_INPUTS`, `SITE`, listeners, pools, TLS, etc.) after
    the three single-source-of-truth decision tables is allowed. -/
structure SiteLocal (driver : Driver Config Program H C R) (project : Config → Input Unit)
    (patterns : ReadPattern) : Prop where
  header : ∀ c b, NixValid (project c) → driver.prepare c = .ok b →
    ∃ tail, b.site = (SiteText.renderHeader (project c) ++ tail).toUTF8
  count : ∀ c b, NixValid (project c) → driver.prepare c = .ok b →
    b.hosts.val.length = (project c).hosts.length
  host : ∀ c b (wf : NixValid (project c)) (prep : driver.prepare c = .ok b)
    (j : HostId (project c)) (i : Usize), i.val = j.val → ∀ tagged body plans,
    driver.compile.call b.compiler (i,b.hosts.val[j.val]'(by
      rw [count c b wf prep]; exact j.isLt)) = .ok (tagged,body,plans) →
    Compiled patterns ((project c).hosts.get j) tagged body plans

theorem SiteLocal.toLocal {project : Config → Input Unit} {patterns : ReadPattern}
    (api : SiteLocal driver project patterns) :
    Local driver project patterns SiteText.read where
  metadata c b wf prep := by
    obtain ⟨tail, hsite⟩ := api.header c b wf prep
    rw [hsite]
    exact SiteText.roundtrip (project c) tail
  count := api.count
  host := api.host

theorem siteSource {project : Config → Input Unit} {patterns : ReadPattern}
    (api : SiteLocal driver project patterns) :
    CodegenCorrect project patterns (retain (EmitterProof.build project (environment driver)))
      (DecisionProof.execution (decoder SiteText.read)) :=
  source api.toLocal

theorem siteRequests {project : Config → Input Unit} {patterns : ReadPattern}
    (api : SiteLocal driver project patterns) :
    ∀ c f p (h : RustAccepted project (EmitterProof.build project (environment driver)) c f p),
      ∃ ok : PatternsDefined patterns (project c), ∀ j : HostId (project c),
        ∀ (ctx : Spec.Context (routeCount (project c) j) (project c).policies.length)
          (size : SessionInput.fits ctx) raw,
        ReaderDecision.interpret SiteText.read f j.val (SessionInput.encode ctx size) raw =
          some (Spec.decidePath (meaning h.nix ok j) ctx raw) :=
  requests api.toLocal

theorem siteUniversal {exports : Config → Prop} {run : Execution Unit Program}
    {project : Config → Input Unit} {patterns : ReadPattern}
    (frontend : ∀ c, exports c → NixValid (project c))
    (api : SiteLocal driver project patterns) (backend : Implements SiteText.read driver.rustc run) :
    Universal exports project patterns (EmitterProof.build project (environment driver)) run :=
  universal frontend api.toLocal backend

/-- Concrete `site.rs` header + unified `CoreExpr` pattern obligation discharging
    both `SiteReader` (via `Contract.SiteText.read`) and `ReadPattern` (via
    `Contract.Pattern.read` combining `compileProgram` and `Template.requestedGroups`). -/
abbrev FullLocal (driver : Driver Config Program H C R) (project : Config → Input Unit)
    (frontend : Pattern.Frontend) : Prop :=
  SiteLocal driver project (Pattern.read frontend)

theorem fullSource {project : Config → Input Unit} {frontend : Pattern.Frontend}
    (api : FullLocal driver project frontend) :
    CodegenCorrect project (Pattern.read frontend)
      (retain (EmitterProof.build project (environment driver)))
      (DecisionProof.execution (decoder SiteText.read)) :=
  siteSource api

theorem fullRequests {project : Config → Input Unit} {frontend : Pattern.Frontend}
    (api : FullLocal driver project frontend) :
    ∀ c f p (h : RustAccepted project (EmitterProof.build project (environment driver)) c f p),
      ∃ ok : PatternsDefined (Pattern.read frontend) (project c), ∀ j : HostId (project c),
        ∀ (ctx : Spec.Context (routeCount (project c) j) (project c).policies.length)
          (size : SessionInput.fits ctx) raw,
        ReaderDecision.interpret SiteText.read f j.val (SessionInput.encode ctx size) raw =
          some (Spec.decidePath (meaning h.nix ok j) ctx raw) :=
  siteRequests api

theorem fullUniversal {exports : Config → Prop} {run : Execution Unit Program}
    {project : Config → Input Unit} {frontend : Pattern.Frontend}
    (exportValid : ∀ c, exports c → NixValid (project c))
    (api : FullLocal driver project frontend) (backend : Implements SiteText.read driver.rustc run) :
    Universal exports project (Pattern.read frontend)
      (EmitterProof.build project (environment driver)) run :=
  siteUniversal exportValid api backend

end GateStudy.Producer
#print axioms GateStudy.Contract.host_rules
#print axioms GateStudy.Contract.SiteText.roundtrip
#print axioms GateStudy.Contract.SiteText.decode_roundtrip
#print axioms GateStudy.Producer.output
#print axioms GateStudy.Producer.trace
#print axioms GateStudy.Producer.lowering
#print axioms GateStudy.Producer.source
#print axioms GateStudy.Producer.compiler
#print axioms GateStudy.Producer.requests
#print axioms GateStudy.Producer.universal
#print axioms GateStudy.Producer.SiteLocal.toLocal
#print axioms GateStudy.Producer.siteSource
#print axioms GateStudy.Producer.siteRequests
#print axioms GateStudy.Producer.siteUniversal
#print axioms GateStudy.Producer.fullSource
#print axioms GateStudy.Producer.fullRequests
#print axioms GateStudy.Producer.fullUniversal
