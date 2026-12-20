import Compose.ModuleText
import Compose.BodyText

open GateStudy.Spec GateStudy.Contract GateStudy.DecisionProof
namespace GateStudy.FilesProof

variable {α Config Program : Type}
abbrev SiteReader (α : Type) := ByteArray → Option (Metadata.Tables α)

/-- The selectors and predicates are decoded from UTF-8 alone. Only the
    site.rs data reader is still supplied by the caller. -/
def decoder (site : SiteReader α) : Decoder α Files where
  predicate files := EmitterProof.evaluate files.policies
  selector files j := (ModuleText.read BodyText.read files.selectors).bind (·[j]?)
  tables files := site files.site

variable {site : SiteReader α} {d : Input α} {patterns : ReadPattern} {wf : NixValid d}
  {ok : PatternsDefined patterns d} {files : Files}

abbrev Traces (site : SiteReader α) (wf : NixValid d) (ok : PatternsDefined patterns d)
    (files : Files) :=
  LinkProof.Fragments (SelectorText.syntaxOf site PlanText.Generated) wf ok files SelectorText.Emitted

theorem linked (g : Traces site wf ok files) : Linked (decoder site) wf ok files := by
  have syntactic : ∀ h ∈ g.hosts, PlanText.Generated h.plans ∧
      ∃ a, ModuleText.Frame BodyText.read h a := by
    intro h mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨plans,emit⟩ := g.lower ⟨i,by rw [← g.length]; exact hi⟩
    obtain ⟨a,_,framed⟩ := BodyText.framed emit
    exact ⟨plans,a,framed⟩
  obtain ⟨xs,parsed,_,indexed⟩ := ModuleText.roundtrip BodyText.read g.hosts syntactic
  rw [← (ModuleProof.exact_source g.calls).1,← g.output] at parsed
  refine ⟨g.metadata,?_⟩
  intro j
  obtain ⟨a,slot,framed⟩ := indexed j.val (by rw [g.length]; exact j.isLt)
  obtain ⟨b,built,hit⟩ := BodyText.framed (g.lower j).2
  have eq : some (a,([] : List Char)) = some (b,[]) := (framed []).symm.trans (hit [])
  have same := (Prod.mk.inj (Option.some.inj eq)).1
  subst b
  refine ⟨a,?_,built⟩
  simp only [decoder,parsed,Option.bind_some,slot]

variable {project : Config → Input α} {env : EmitterProof.Environment Config Program}
    {config : Config} {program : Program}

theorem correct (accepted : RustAccepted project (EmitterProof.build project env) config files program)
    {defined : PatternsDefined patterns (project config)} (g : Traces site accepted.nix defined files) :
    Correct (execution (decoder site)) accepted.nix defined files :=
  DecisionProof.correct (linked g) (EmitterProof.accepted_bytes accepted)

/-- Retain the source files on the very same successful builds. A failed
    Rust compilation still fails and there is no additional acceptance test. -/
def retain (b : Build Config Program) : Build Config Files where
  codegen := b.codegen
  rustc f := match b.rustc f with
    | .error e => .error e
    | .ok _ => .ok f

theorem domain (b : Build Config Program) (out : Files) :
    RustAccepted project (retain b) config files out ↔
      out = files ∧ ∃ p, RustAccepted project b config files p := by
  constructor
  · intro h
    have compiled := h.compiled
    simp only [retain] at compiled
    cases call : b.rustc files with
    | error => simp [call] at compiled
    | ok p =>
      rw [call] at compiled
      exact ⟨(Except.ok.inj compiled).symm,p,h.nix,h.generated,call⟩
  · rintro ⟨rfl,p,h⟩
    exact ⟨h.nix,h.generated,by simp [retain,h.compiled]⟩

def Lowering (project : Config → Input α) (patterns : ReadPattern)
    (env : EmitterProof.Environment Config Program) (site : SiteReader α) : Prop :=
  ∀ config files program
    (accepted : RustAccepted project (EmitterProof.build project env) config files program),
    ∃ ok : PatternsDefined patterns (project config), Nonempty (Traces site accepted.nix ok files)

theorem source (lower : Lowering project patterns env site) :
    CodegenCorrect project patterns (retain (EmitterProof.build project env))
      (execution (decoder site)) := by
  intro c f out h
  obtain ⟨rfl,p,accepted⟩ := (domain _ _).mp h
  obtain ⟨defined,⟨g⟩⟩ := lower c _ p accepted
  exact ⟨defined,correct accepted g⟩

/-- Trust boundary for compiling the supported Rust subset. This relation
    mentions no Nix input, reference policy, route rules or generator.
    It requires agreement only for defined observations of the files. -/
structure Implements (site : SiteReader α) (rustc : Files → Except String Program)
    (run : Execution α Program) : Prop where
  policy : ∀ f p, rustc f = .ok p → ∀ i c s v,
    (execution (decoder site)).predicate f i c s = some v → run.predicate p i c s = some v
  select : ∀ f p, rustc f = .ok p → ∀ j n path v,
    (execution (decoder site)).selector f j n path = some v → run.selector p j n path = some v
  request : ∀ f p, rustc f = .ok p → ∀ j n m ctx raw v,
    (execution (decoder site)).request f j n m ctx raw = some v →
      run.request p j n m ctx raw = some v

theorem compiler {run : Execution α Program} (lower : Lowering project patterns env site)
    (backend : Implements site env.rustc run) :
    CodegenCorrect project patterns (EmitterProof.build project env) run := by
  intro c f p accepted
  obtain ⟨defined,⟨g⟩⟩ := lower c f p accepted
  obtain ⟨policy,hosts⟩ := correct accepted g
  refine ⟨defined,fun i k s => backend.policy f p accepted.compiled i k s _ (policy i k s),?_⟩
  intro j
  exact ⟨fun path valid => backend.select f p accepted.compiled _ _ _ _ ((hosts j).1 path valid),
    fun ctx raw => backend.request f p accepted.compiled _ _ _ _ _ _ ((hosts j).2 ctx raw)⟩

end GateStudy.FilesProof
#print axioms GateStudy.FilesProof.linked
#print axioms GateStudy.FilesProof.correct
#print axioms GateStudy.FilesProof.domain
#print axioms GateStudy.FilesProof.source
#print axioms GateStudy.FilesProof.compiler
