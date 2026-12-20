import Emit.PlainText

open Aeneas Aeneas.Std GateStudy.PlainEmitProof GateStudy.SourceProof
open GateStudy.TreeProof GateStudy.LoopProof
namespace GateStudy.BindProof

abbrev Keys := List Nat
abbrev Available (blocks : Blocks) (keys : Keys) : Prop :=
  ∀ k ∈ keys, (blocks.lookup k).isSome

/- Inline decisions are unconstrained. Each explicit jump contributes
   its target to the worklist, even inside an inlined child. -/
mutual
inductive Transfer (a : Program) (t : Option TableText.Table) :
    Instruction → String → Body → String → Keys → Prop where
  | done {s out w} (call : Writes s (.Return w) out) :
      Transfer a t (.done (w.map UScalar.val)) s (.done (w.map UScalar.val)) out []
  | delegate {s out row table} (found : t = some table) (same : SameTable a table)
      (call : Writes s (.Delegate row) out) :
      Transfer a t (.table row.val) s (.table row.val) out []
  | jump {s out i} (call : Writes s (.Jump i) out) :
      Transfer a t (.block i.val) s (.jump i.val) out [i.val]
  | inline {i s next out w arms keys} (id : a.answer i = w.map UScalar.val)
      (call : Writes s (.Branch w) next)
      (entries : Branches a t (a.block i).fallback.1 (a.block i).arms next arms out keys) :
      Transfer a t (.block i) s (.branch (w.map UScalar.val) arms) out keys
inductive Branches (a : Program) (t : Option TableText.Table) :
    Instruction → List (NativeProof.Arm Instruction) → String → Cases → String → Keys → Prop where
  | fallback {s next last out body l keys} (start : Writes s .Default next)
      (action : Transfer a t l next body last keys) (stop : Writes last .EndBranch out) :
      Branches a t l [] s (.fallback body) out keys
  | arm {x : NativeProof.Arm Instruction} {xs l s next last more out body arms left right}
      (start : Writes s (.Arm x.keys) next) (action : Transfer a t x.action.1 next body last left)
      (stop : Writes last .Close more) (rest : Branches a t l xs more arms out right) :
      Branches a t l (x::xs) s (.arm (NativeProof.labels x) body arms) out (left ++ right)
end

variable {a : Program} {t : Option TableText.Table} {s out : String} {l : Instruction}
    {keys : Keys} {xs : List (NativeProof.Arm Instruction)} {arms : Cases}

def code (t : Option TableText.Table) (blocks : Blocks) : Source := ⟨t,blocks,.jump 0⟩

theorem branches (h : Branches a t l xs s arms out keys) :
    Matches s arms out ∧ ∀ blocks, Available blocks keys → Arms a (code t blocks) l xs arms := by
  induction h using Branches.rec
      (motive_1 := fun l s body out keys _ =>
        Block s body out ∧ ∀ blocks, Available blocks keys → Shape a (code t blocks) l body) with
  | done call => exact ⟨.done call,fun _ _ => .done _⟩
  | delegate found same call => exact ⟨.table call,fun _ _ => .table _ found same⟩
  | jump call => exact ⟨.jump call,fun _ avail => .jump _ (avail _ List.mem_cons_self)⟩
  | inline id call _ ih =>
    refine ⟨.branch call ih.1,?_⟩
    intro blocks avail
    rw [← id]
    exact .branch _ (ih.2 blocks avail)
  | fallback start _ stop ih =>
    exact ⟨.fallback start ih.1 stop,fun blocks avail => .fallback (ih.2 blocks avail)⟩
  | @arm x xs l s next last more out body arms left right start action stop rest ih tail =>
    refine ⟨.arm start x.nonempty x.bounded ih.1 stop tail.1,?_⟩
    intro blocks avail
    rw [← NativeProof.Arm.expand]
    exact .arm (ih.2 blocks (fun k mem => avail k (List.mem_append_left _ mem)))
      (tail.2 blocks (fun k mem => avail k (List.mem_append_right _ mem)))


abbrev SetOfIds := Nat → Prop

/-- The worklist is modeled extensionally. Only fresh pops write labels.
    Duplicate pops are discarded without writing anything. -/
inductive Loop (a : Program) (t : Option TableText.Table) :
    SetOfIds → SetOfIds → String → Blocks → String → Prop where
  | finish {done s out} (call : Writes s .Finish out) :
      Loop a t (fun _ => False) done s [] out
  | skip {todo done : SetOfIds} {s blocks out i} (pop : todo i) (dup : done i)
      (rest : Loop a t (fun k => todo k ∧ k ≠ i) done s blocks out) :
      Loop a t todo done s blocks out
  | emit {todo done : SetOfIds} {s pos next last more blocks out} {i : Usize} {w : Option U32} {arms keys}
      (pop : todo i.val) (fresh : ¬done i.val)
      (start : Writes s (.Label i) pos) (winner : a.answer i.val = w.map UScalar.val)
      (head : Writes pos (.Branch w) next)
      (body : Branches a t (a.block i.val).fallback.1 (a.block i.val).arms next arms last keys)
      (endBlock : Writes last .Close more)
      (rest : Loop a t (fun k => (todo k ∧ k ≠ i.val) ∨ k ∈ keys)
        (fun k => done k ∨ k = i.val) more blocks out) :
      Loop a t todo done s ((i.val,.branch (w.map UScalar.val) arms)::blocks) out

variable {todo done : SetOfIds} {blocks : Blocks}

theorem calls (loop : Loop a t todo done s blocks out) : Calls s blocks out := by
  induction loop with
  | finish call => exact .finish call
  | skip _ _ _ ih => exact ih
  | emit _ _ start _ head body stop _ ih =>
    exact .label start (.branch head (branches body).1) stop ih

theorem coverage (loop : Loop a t todo done s blocks out)
    (k : Nat) (mem : todo k) : done k ∨ (blocks.lookup k).isSome := by
  induction loop with
  | finish => contradiction
  | @skip todo done s blocks out i pop dup rest ih =>
    by_cases eq : k = i
    · exact .inl (eq.symm ▸ dup)
    exact ih ⟨mem,eq⟩
  | @emit todo done s pos next last more blocks out i w arms keys pop fresh start winner head body stop rest ih =>
    by_cases eq : k = i.val
    · simp [eq]
    rcases ih (.inl ⟨mem,eq⟩) with (known | bad) | found
    · exact .inl known
    · contradiction
    · exact .inr ((List.sublist_cons_self _ _).lookup_isSome found)

def Correct (a : Program) (src : Source) (k : Nat) (expr : Body) :=
  ∃ cases, expr = .branch (a.answer k) cases ∧
    Arms a src (a.block k).fallback.1 (a.block k).arms cases

theorem bodies (loop : Loop a t todo done s blocks out)
    (all : Blocks) (prior : ∀ k, done k → (all.lookup k).isSome)
    (incl : blocks.Sublist all) :
    ∀ p ∈ blocks, Correct a (code t all) p.1 p.2 := by
  induction loop with
  | finish => simp
  | skip _ _ _ ih => exact ih prior incl
  | @emit todo done s pos next last more blocks out i w arms keys pop fresh start winner head body stop rest ih =>
    have known (k : Nat) (h : done k ∨ k = i.val) : (all.lookup k).isSome := by
      rcases h with mem|rfl
      · exact prior _ mem
      · exact incl.lookup_isSome (by simp)
    have tail : blocks.Sublist all := (List.sublist_cons_self _ _).trans incl
    have avail : Available all keys := by
      intro k mem
      exact (coverage rest k (.inr mem)).elim (known k) tail.lookup_isSome
    intro p h
    rcases List.mem_cons.mp h with rfl|later
    · exact ⟨arms,by simp [winner],(branches body).2 all avail⟩
    · exact ih known tail p later

abbrev Started (a : Program) (t : Option TableText.Table) :=
  Loop a t (fun k => k = 0) (fun _ => False)

theorem labels (loop : Started a t s blocks out) : Labels a (code t blocks) := by
  intro i expr hit
  change blocks.lookup i = some expr at hit
  obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  apply bodies loop blocks (by simp) (.refl _) (i,expr)
  rw [eq]
  exact List.mem_append_right _ List.mem_cons_self

open GateStudy.Spec GateStudy.DecisionProof

theorem built {rules : Routing.Rules n} (build : Build rules) (plans : String)
    (emission : PlainArrayProof.Emission PlainEmitProof.view build.locations a)
    (root : a.entry = .block 0) (pre : PlainText.Prefix s t)
    {next : String} (start : Writes s .Start next) (loop : Started a t next blocks out) :
    ∃ result, PlainText.read (ModuleProof.code (PlainText.host out plans)) = some result ∧
      Built rules result := by
  exact PlainText.nativeBuilt build plans emission pre start (calls loop) (labels loop) root
    ((coverage loop 0 rfl).resolve_left id)

end GateStudy.BindProof
#print axioms GateStudy.BindProof.labels
#print axioms GateStudy.BindProof.built
