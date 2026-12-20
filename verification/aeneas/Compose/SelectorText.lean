import Emit.GraphInput
import Shared.PlanText
import Emit.TagDriver
import Emit.GraphProof
import Emit.TagText
import Emit.OuterProof
import Compose.LinkProof

open GateStudy.Spec GateStudy.Contract GateStudy.DecisionProof
namespace GateStudy.SelectorText

variable {n : Nat} {rules : Routing.Rules n} {host : ModuleProof.Host}

/-- The plain adapter starts with fn. Both forms of tagged entry start
    with a declaration. The chosen reader must consume the entire body. -/
def read (text : String) : Option Selector :=
  if text.toList.head? = some 'f' then PlainText.read text else TagText.read text

/-- The successful max() on graph.rows.map(count) fixes the printed size. -/
def Maximum (graph : TDFA.Machine) (size : Nat) :=
  (graph.toList.map TDFA.Row.count).max? = some size

theorem capacity {graph : TDFA.Machine} {size : Nat} (m : Maximum graph size) :
    RegisterProof.Capacity graph size := by
  intro r mem
  exact (List.max?_eq_some_iff.mp m).2 _ (List.mem_map.mpr ⟨r,by simpa using mem,rfl⟩)

inductive Emitted (rules : Routing.Rules n) : ModuleProof.Host → Prop where
  | plain {flags text} (build : PlainEmitProof.Build rules)
      (render : OuterProof.Render build.locations flags text) (plans : String)
      (printed : generator.plans.write EmitterProof.writer "" build.mode.table = .ok plans) :
      Emitted rules ⟨false,text,plans⟩
  | captured {L : Type} {code : HandoffProof.Code L} {t : PackedProof.Table}
      {a : NativeProof.Mixed code t} {size text} {g h : TDFA.Machine}
      (build : TaggedProof.Build rules g) (reduce : ReductionProof.Reduces g h)
      (layout : HandoffProof.Layout code h)
      (checked : GraphInput.Checked build.live.plans h)
      (bank : Maximum h size) (calls : TagDriver.Render a size text)
      (plans : String)
      (printed : generator.plans.write EmitterProof.writer "" build.live.plans = .ok plans) :
      Emitted rules ⟨true,text,plans⟩

/-- The slot list used for capture liveness and the pieces recovered
    from the printed plan table come from the same Rust allocation. -/
theorem plans (emit : Emitted rules host) :
    ∃ table, PlanGroups.Aligned rules table ∧
      generator.plans.write EmitterProof.writer "" table = .ok host.plans ∧
      PlanText.read host.plans = some (PlanProof.entries table) := by
  cases emit with
  | plain build _ _ printed =>
    exact ⟨_,build.mode.aligned,printed,by rw [PlanProof.emitted printed,PlanText.roundtrip]⟩
  | captured build _ _ _ _ _ _ printed =>
    exact ⟨_,build.aligned,printed,by rw [PlanProof.emitted printed,PlanText.roundtrip]⟩

theorem generated (emit : Emitted rules host) : PlanText.Generated host.plans := by
  obtain ⟨table,_,call,_⟩ := plans emit
  exact .write table call

#print axioms plans
#print axioms generated

theorem built (emit : Emitted rules host) :
    ∃ a, read (ModuleProof.code host) = some a ∧ Built rules a := by
  cases emit with
  | @plain flags text build render plans _ =>
    have hd : (ModuleProof.code ⟨false,text,plans⟩).toList.head? = some 'f' := by
      simp only [ModuleProof.code,Bool.false_eq_true,↓reduceIte,String.toList_append]
      rfl
    simp only [read,hd,↓reduceIte]
    exact OuterProof.built build render plans
  | @captured L code t a size text g h build reduce layout checked bank calls plans _ =>
    obtain ⟨program,link,printed,same,labels,entry⟩ := TagDriver.emitted calls
    rw [← same] at bank
    have wf := checked.valid
    refine ⟨.captured program,?_,.captured build reduce layout wf (capacity bank) labels entry⟩
    have hd : text.toList.head? ≠ some 'f' := by
      cases printed with
      | native e =>
        simp only [String.toList_append,List.append_assoc]
        change some 'l' ≠ some 'f'
        decide
      | packed parts length valid e =>
        simp only [PackedText.source,ByteText.source,ByteText.literal,String.toList_append,List.append_assoc]
        change some 's' ≠ some 'f'
        decide
    change read text = _
    simp only [read,hd,↓reduceIte]
    exact TagText.roundtrip printed

theorem selection (emit : Emitted rules host) (path : Path.Bytes) (valid : Path.Canonical path) :
    (read (ModuleProof.code host)).bind (fun a => a.run path n) =
      some (Routing.select rules path) := by
  obtain ⟨a,parsed,proof⟩ := built emit
  rw [parsed,Option.bind_some]
  exact DecisionProof.selection proof valid

variable {α Config Program : Type}

def syntaxOf (site : ByteArray → Option (Metadata.Tables α)) (plans : String → Prop) :
    LinkProof.Syntax α := ⟨site,read,plans⟩

/-- Use the same source reader for every accepted build, host and request.
    The frontend still owes the generator traces, and the backend owns
    the meaning of this restricted Rust subset. -/
theorem compiler (project : Config → Input α) (patterns : ReadPattern)
    (env : EmitterProof.Environment Config Program) (decoder : Decoder α Program)
    (site : ByteArray → Option (Metadata.Tables α))
    (policy : EmitterProof.RustMatch env.rustc (execution decoder))
    (backend : LinkProof.Backend (syntaxOf site PlanText.Closed) env.rustc decoder)
    (lowering : ∀ config files program
      (accepted : RustAccepted project (EmitterProof.build project env) config files program),
      ∃ ok : PatternsDefined patterns (project config),
        Nonempty (LinkProof.Fragments (syntaxOf site PlanText.Generated) accepted.nix ok files Emitted)) :
    CodegenCorrect project patterns (EmitterProof.build project env) (execution decoder) := by
  apply LinkProof.compiler project patterns env decoder (syntaxOf site PlanText.Closed) policy backend
  intro config files program accepted
  obtain ⟨ok,⟨g⟩⟩ := lowering config files program accepted
  refine ⟨ok,⟨⟨g.hosts,g.length,g.text,g.ranges,g.calls,g.output,g.metadata,?_⟩⟩⟩
  intro j
  exact ⟨PlanText.closed (g.lower j).1,built (g.lower j).2⟩

end GateStudy.SelectorText
#print axioms GateStudy.SelectorText.capacity
#print axioms GateStudy.SelectorText.built
#print axioms GateStudy.SelectorText.selection
#print axioms GateStudy.SelectorText.compiler
