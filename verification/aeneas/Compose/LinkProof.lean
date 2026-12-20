import Shared.ModuleProof
import Emit.DecisionProof

open GateStudy.Spec GateStudy.Contract GateStudy.DecisionProof
namespace GateStudy.LinkProof

variable {α Config Program : Type}

/-- A fixed reader of the emitted fragments. It sees neither a Nix
    declaration nor a reference action. Only a complete function body
    (including the plain adapter when present) can yield a selector. -/
structure Syntax (α : Type) where
  site : ByteArray → Option (Metadata.Tables α)
  body : String → Option Selector
  plans : String → Prop

/-- Backend contract for the module wrapper. Only closed fragments in
    the supported Rust subset are admitted. Neither route semantics nor
    the expected result of any request is an input. -/
def Backend (reader : Syntax α) (rustc : Files → Except String Program)
    (decoder : Decoder α Program) : Prop :=
  ∀ files program hosts tables,
    rustc files = .ok program →
    reader.site files.site = some tables →
    files.selectors = (ModuleProof.source hosts).toUTF8 →
    (∀ h ∈ hosts, reader.plans h.plans ∧ (reader.body (ModuleProof.code h)).isSome) →
    decoder.tables program = some tables ∧
      ∀ j, decoder.selector program j =
        hosts[j]?.bind (fun h => reader.body (ModuleProof.code h))

variable {d : Input α} {read : ReadPattern}

/-- The outstanding obligations are now local to the inputs and emitted
    fragments. There is no premise about the linked program's selectors. -/
structure Fragments (reader : Syntax α) (wf : NixValid d) (ok : PatternsDefined read d)
    (files : Files) (accept : {n : Nat} → Routing.Rules n → ModuleProof.Host → Prop) where
  hosts : List ModuleProof.Host
  length : hosts.length = d.hosts.length
  text : String
  ranges : List (Nat × Nat)
  calls : ModuleProof.Calls 0 hosts "" "" ranges text
  output : files.selectors = text.toUTF8
  metadata : reader.site files.site = some (Metadata.render d)
  lower : ∀ j : HostId d,
    let host := hosts[j.val]'(by rw [length]; exact j.isLt)
    reader.plans host.plans ∧ accept (meaning wf ok j).rules host

def BuiltBody (reader : Syntax α) {n : Nat} (rules : Routing.Rules n) (host : ModuleProof.Host) :=
  ∃ a, reader.body (ModuleProof.code host) = some a ∧ Built rules a

abbrev Generated (reader : Syntax α) (wf : NixValid d) (ok : PatternsDefined read d)
    (files : Files) := Fragments reader wf ok files (BuiltBody reader)

variable {reader : Syntax α} {wf : NixValid d} {ok : PatternsDefined read d}
    {files : Files} {program : Program} {decoder : Decoder α Program}
    {rustc : Files → Except String Program}

theorem linked (backend : Backend reader rustc decoder)
    (compiled : rustc files = .ok program) (g : Generated reader wf ok files) :
    Linked decoder wf ok program := by
  have valid : ∀ h ∈ g.hosts, reader.plans h.plans ∧ (reader.body (ModuleProof.code h)).isSome := by
    intro h mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨closed,a,parsed,_⟩ := g.lower ⟨i,by rw [← g.length]; exact hi⟩
    exact ⟨closed,Option.isSome_of_eq_some parsed⟩
  have exactFile := g.output.trans (ModuleProof.exact_source g.calls).1
  obtain ⟨tables,slots⟩ := backend files program g.hosts _ compiled g.metadata exactFile valid
  refine ⟨tables,?_⟩
  intro j
  obtain ⟨_,a,parsed,built⟩ := g.lower j
  refine ⟨a,?_,built⟩
  rw [slots,List.getElem?_eq_getElem (by rw [g.length]; exact j.isLt)]
  exact parsed

theorem compiler (project : Config → Input α) (read : ReadPattern)
    (env : EmitterProof.Environment Config Program) (decoder : Decoder α Program)
    (reader : Syntax α)
    (policy : EmitterProof.RustMatch env.rustc (execution decoder))
    (backend : Backend reader env.rustc decoder)
    (lowering : ∀ config files program
      (accepted : RustAccepted project (EmitterProof.build project env) config files program),
      ∃ ok : PatternsDefined read (project config),
        Nonempty (Generated reader accepted.nix ok files)) :
    CodegenCorrect project read (EmitterProof.build project env) (execution decoder) := by
  apply DecisionProof.compiler project read env decoder policy
  intro config files program accepted
  obtain ⟨ok,⟨parts⟩⟩ := lowering config files program accepted
  exact ⟨ok,linked backend accepted.compiled parts⟩

#print axioms GateStudy.LinkProof.linked
#print axioms GateStudy.LinkProof.compiler
end GateStudy.LinkProof
