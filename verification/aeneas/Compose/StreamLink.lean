import Compose.StreamProof
import Compose.FilesProof

open Aeneas Aeneas.Std GateStudy.Contract GateStudy.FilesProof GateStudy.StreamProof
namespace GateStudy.StreamLink

variable {α Config Program : Type} {d : Input α} {patterns : ReadPattern}
    {wf : NixValid d} {ok : PatternsDefined patterns d} {files : Files} {site : SiteReader α}

/-- The outer Rust loop is a single extracted call. The remaining
    callback obligation is local to one input host at its actual index. -/
structure BuildTrace (site : SiteReader α) (wf : NixValid d) (ok : PatternsDefined patterns d)
    (files : Files) where
  H : Type
  C : Type
  R : Type
  hosts : Slice H
  count : hosts.val.length = d.hosts.length
  fn : Compiler H C
  compile : C
  record : Record R
  log : R
  src : String
  table : String
  view : Str
  text : String
  generated : selectors.stream ModuleProof.buffer fn record hosts "" "" compile log = .ok (src,table)
  borrowed : alloc.string.String.as_str table = .ok view
  finished : selectors.finish ModuleProof.buffer src view = .ok text
  output : files.selectors = text.toUTF8
  metadata : site files.site = some (Metadata.render d)
  host : ∀ (j : HostId d) (i : Usize), i.val = j.val → ∀ tagged body plans,
    fn.call compile (i,hosts.val[j.val]'(by rw [count]; exact j.isLt)) =
      .ok (tagged,body,plans) →
      PlanText.Generated plans ∧
        SelectorText.Emitted (meaning wf ok j).rules ⟨tagged,body,plans⟩

theorem traces (b : BuildTrace site wf ok files) : Nonempty (Traces site wf ok files) := by
  obtain ⟨hs,ranges,⟨len,calls⟩,written⟩ := stream b.fn b.record b.compile b.hosts b.log
    b.src b.table b.text b.view b.generated b.borrowed b.finished
  refine ⟨⟨hs,len.trans b.count,b.text,ranges,written,b.output,b.metadata,?_⟩⟩
  intro j
  obtain ⟨i,idx,call⟩ := calls j.val (by rw [b.count]; exact j.isLt)
  exact b.host j i (by simpa using idx) _ _ _ call

theorem lowering (project : Config → Input α) (patterns : ReadPattern)
    (env : EmitterProof.Environment Config Program) (site : SiteReader α)
    (trace : ∀ c f p (h : RustAccepted project (EmitterProof.build project env) c f p),
      ∃ ok : PatternsDefined patterns (project c), Nonempty (BuildTrace site h.nix ok f)) :
    Lowering project patterns env site := by
  intro c f p h
  obtain ⟨ok,⟨b⟩⟩ := trace c f p h
  exact ⟨ok,traces b⟩

end GateStudy.StreamLink
#print axioms GateStudy.StreamLink.traces
#print axioms GateStudy.StreamLink.lowering
