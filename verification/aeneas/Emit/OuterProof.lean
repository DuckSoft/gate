import Emit.CollectProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.PlainEmitProof GateStudy.PlainLayoutProof
open GateStudy.PrepareProof GateStudy.CollectProof GateStudy.BindProof GateStudy.TreeProof
open GateStudy.selectors.native GateStudy.WalkVec GateStudy.ModuleProof
namespace GateStudy.OuterProof

variable {rows : TargetProof.States} {flags : Slice Bool} {os : Vec Usize} {s : String}

abbrev Arm := NativeProof.Arm Instruction

/- Only primitive calls and the target IDs they visit are recorded.
   No syntax tree, parsed selector or jump coverage is assumed. -/
mutual
inductive Edge (p : Prepared rows flags os s) (blocks : Blocks) (shared : Slice Bool) :
    Usize → String → String → Keys → Prop where
  | done {q depth a b}
      (call : transition buffer a rows flags os.slice shared q depth = .ok (.Done,b)) :
      Edge p blocks shared q a b []
  | schedule {q depth a b}
      (call : transition buffer a rows flags os.slice shared q depth = .ok (.Schedule,b)) :
      Edge p blocks shared q a b [q.val]
  | inline {q depth a b c r keys}
      (call : transition buffer a rows flags os.slice shared q depth = .ok (.Inline,a))
      (read : rows.val[q.val]? = some r)
      (it : Iteration r (blocks q.val) (jump p.layout))
      (start : Writes a (.Branch r.winner) b)
      (entries : Cases p blocks shared it.omitted it.keys (blocks q.val).arms b c keys) :
      Edge p blocks shared q a c keys
inductive Cases (p : Prepared rows flags os s) (blocks : Blocks) (shared : Slice Bool) :
    Usize → List Usize → List Arm → String → String → Keys → Prop where
  | fallback {q a b c out keys} (start : Writes a .Default b)
      (transfer : Edge p blocks shared q b c keys) (stop : Writes c .EndBranch out) :
      Cases p blocks shared q [] [] a out keys
  | arm {q k ks xs a b c d out left right} {x : Arm}
      (start : Writes a (.Arm x.keys) b) (transfer : Edge p blocks shared k b c left)
      (stop : Writes c .Close d) (later : Cases p blocks shared q ks xs d out right) :
      Cases p blocks shared q (k::ks) (x::xs) a out (left ++ right)
end

variable {p : Prepared rows flags os s} {blocks : Blocks} {shared : Slice Bool}
    {q : Usize} {ks : List Usize} {xs : List Arm} {a b : String} {keys : Keys}

noncomputable def Actions (p : Prepared rows flags os s) :=
  List.Forall₂ (fun k (x : Arm) => x.action.1 = jump p.layout k)

theorem actions {row : state.State} {block : NativeProof.Block Instruction}
    (it : Iteration row block (jump p.layout)) : Actions p it.keys block.arms :=
  List.Forall₂.imp (fun _ _ h => h.2) it.arms

theorem cases_correct (h : Cases p blocks shared q ks xs a b keys) (acts : Actions p ks xs) :
    ∃ arms, Branches (p.program blocks) p.table (jump p.layout q) xs a arms b keys := by
  induction h using Cases.rec
      (motive_1 := fun q a b keys _ => ∃ body,
        Transfer (p.program blocks) p.table (jump p.layout q) a body b keys) with
  | done call =>
    cases TransferProof.transition_correct p blocks call with
    | done action => exact ⟨_,action⟩
  | schedule call =>
    cases TransferProof.transition_correct p blocks call with
    | schedule action => exact ⟨_,action⟩
  | @inline q depth a b c r keys call read it start entries ih =>
    cases TransferProof.transition_correct p blocks call with
    | inline next =>
      rw [next]
      obtain ⟨arms,h⟩ := ih (actions it)
      rw [← it.fallback] at h
      exact ⟨_,.inline (by simp [Prepared.program,PrepareProof.native,read]) start h⟩
  | fallback start transfer stop ih =>
    obtain ⟨_,action⟩ := ih
    exact ⟨_,.fallback start action stop⟩
  | arm start transfer stop later ih tail =>
    obtain ⟨_,action⟩ := ih
    cases acts with
    | cons head rest =>
      obtain ⟨_,other⟩ := tail rest
      rw [← head] at action
      exact ⟨_,.arm start action stop other⟩

inductive Work (p : Prepared rows flags os s) (blocks : Blocks) (shared : Slice Bool) :
    SetOfIds → SetOfIds → String → String → Prop where
  | finish {done a out} (call : Writes a .Finish out) :
      Work p blocks shared (fun _ => False) done a out
  | skip {todo done : SetOfIds} {a out i} (pop : todo i) (dup : done i)
      (rest : Work p blocks shared (fun k => todo k ∧ k ≠ i) done a out) :
      Work p blocks shared todo done a out
  | emit {todo done : SetOfIds} {q : Usize} {r a b c d e out keys}
      (pop : todo q.val) (fresh : ¬done q.val)
      (label : Writes a (.Label q) b) (read : rows.val[q.val]? = some r)
      (it : Iteration r (blocks q.val) (jump p.layout))
      (start : Writes b (.Branch r.winner) c)
      (entries : Cases p blocks shared it.omitted it.keys (blocks q.val).arms c d keys)
      (stop : Writes d .Close e)
      (rest : Work p blocks shared (fun k => (todo k ∧ k ≠ q.val) ∨ k ∈ keys)
        (fun k => done k ∨ k = q.val) e out) :
      Work p blocks shared todo done a out

theorem work {todo done} (h : Work p blocks shared todo done a b) :
    ∃ labels, Loop (p.program blocks) p.table todo done a labels b := by
  induction h with
  | finish call => exact ⟨_,.finish call⟩
  | skip pop dup rest ih =>
    obtain ⟨_,later⟩ := ih
    exact ⟨_,.skip pop dup later⟩
  | emit pop fresh label read it start entries stop rest ih =>
    obtain ⟨_,later⟩ := ih
    obtain ⟨_,body⟩ := cases_correct entries (actions it)
    rw [← it.fallback] at body
    exact ⟨_,.emit pop fresh label (by simp [Prepared.program,PrepareProof.native,read])
      start body stop later⟩

/-- A successful table call fixes the branch of the Rust driver.
    The native case records only primitive calls and map iteration.
    The table-only case immediately returns the emitted buffer. -/
inductive Render (rows : TargetProof.States) (flags : Slice Bool) : String → Prop where
  | direct {text} (run : state.table buffer ColumnProof.intern rows flags "" (fun _ => none) =
      .ok (.Ok none,text)) : Render rows flags text
  | native {text os next out shared blocks}
      (run : state.table buffer ColumnProof.intern rows flags "" (fun _ => none) =
        .ok (.Ok (some os),text))
      (trace : ∀ prep : Prepared rows flags os text, Nonempty (Scans prep blocks) ∧
        Work prep blocks shared (fun k => k = 0) (fun _ => False) next out)
      (start : Writes text .Start next) : Render rows flags out

open GateStudy.DecisionProof

theorem built {rules : Routing.Rules n} (build : Build rules)
    (render : Render build.locations flags b) (plans : String) :
    ∃ result, PlainText.read (ModuleProof.code (PlainText.host b plans)) = some result ∧
      Built rules result := by
  cases render with
  | direct run => exact PlainText.directBuilt build plans run
  | @native text os next out shared blocks run trace start =>
    obtain ⟨prep⟩ := prepare run
    obtain ⟨⟨scans⟩,calls⟩ := trace prep
    obtain ⟨labels,loop⟩ := work calls
    exact PrepareProof.built blocks build plans prep (grouping scans) start loop

theorem selection {rules : Routing.Rules n} (build : Build rules)
    (render : Render build.locations flags b) (plans : String)
    (path : Path.Bytes) (valid : Path.Canonical path) :
    (PlainText.read (ModuleProof.code (PlainText.host b plans))).bind (fun a => a.run path n) =
      some (Routing.select rules path) := by
  obtain ⟨a,parse,correct⟩ := built build render plans
  rw [parse,Option.bind_some]
  exact DecisionProof.selection correct valid

end GateStudy.OuterProof
#print axioms GateStudy.OuterProof.cases_correct
#print axioms GateStudy.OuterProof.built
#print axioms GateStudy.OuterProof.selection
