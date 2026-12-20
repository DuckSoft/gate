import Frontend.RouteProof
import Shared.SimulationProof

open Aeneas Aeneas.Std
open GateStudy.Spec GateStudy.RouteProof GateStudy.ControlProof GateStudy.TableProof
namespace GateStudy.DfaProof

variable {n : Nat} {rules : Routing.Rules n} {S T : Type}
  {v : View S (Option U32)} {w : View T (Option U32)}
  {src : Slice S} {dst : Slice T} {m : Slice Usize}

/-- Observe only the winning route, leaving the command trace to the
    tagged-machine argument. A missing state is different from no winner. -/
def Answers (rules : Routing.Rules n) (base : Nat) (v : View S (Option U32))
    (rows : Slice S) : Prop :=
  ∀ p : Path.Bytes, Path.Canonical p →
    ∃ ops out, trace v rows 0#usize (p.map (column base)) = some (ops,out) ∧
      out.map (fun i => i.val) = (Routing.winner rules p).map Fin.val

/-- Link the unminimized state IDs, outgoing destinations and EOF scan
    to the local calls of subset construction. -/
structure Layout (input : Boundary rules) (v : View S (Option U32)) (src : Slice S) where
  id : Fin input.size → Usize
  root : id input.table.root = 0#usize
  row : Fin input.size → S
  read : ∀ q, src.val[(id q).val]? = some (row q)
  output : ∀ q, priority.winner PriorityProof.member input.rows (input.marks q) =
    .ok (v.output (row q))
  edge : ∀ q (b : Fin 128) (k : Usize), k.val = b.val →
    (v.edge (row q) k).1 = id (input.table.next q b)

private theorem follow {input : Boundary rules} (l : Layout input v src)
    (q : Fin input.size) (bs : List (Fin 128)) (ks : List Usize)
    (same : ks.map (fun k => k.val) = bs.map Fin.val) :
    ∃ ops, trace v src (l.id q) ks =
      some (ops, v.output (l.row (bs.foldl input.table.next q))) := by
  induction bs generalizing ks q with
  | nil =>
    simp at same
    subst ks
    exact ⟨[],by simp [trace,l.read]⟩
  | cons b bs ih =>
    cases ks with
    | nil => simp at same
    | cons k ks =>
      simp at same
      obtain ⟨ops,h⟩ := ih (input.table.next q b) ks same.2
      obtain ⟨d,op,edge⟩ : ∃ d op, v.edge (l.row q) k = (d,op) := by
        exact ⟨_,_,rfl⟩
      have dest := l.edge q b k same.1
      simp [edge] at dest
      exact ⟨op :: ops,by simp [trace,l.read,edge,dest,h]⟩

theorem raw_answers {input : Boundary rules} (l : Layout input v src) :
    Answers rules 0 v src := by
  intro p h
  have same : (p.map (column 0)).map (fun k => k.val) = (columns p h).map Fin.val := by
    simp [columns,Function.comp_def,column]
  obtain ⟨ops,run⟩ := follow l input.table.root _ _ same
  rw [l.root] at run
  obtain ⟨out,scan,win⟩ := scan_winner input h
  rw [l.output] at scan
  simp at scan
  subst out
  exact ⟨ops,_,run,win⟩

/-- Either direction is useful. Minimization maps old rows to new ones.
    The winner projection maps tagged rows back to the plain graph. -/
theorem checked {width : Usize} {base : Nat}
    (window : base ≤ 33 ∧ 126 < base + width.val)
    (pass : simulation.check (reader width v w) src dst m = .ok true) :
    Answers rules base v src ↔ Answers rules base w dst := by
  have same (p : Path.Bytes) (h : Path.Canonical p) :
      trace v src 0#usize (p.map (column base)) =
      trace w dst 0#usize (p.map (column base)) := by
    obtain ⟨_,_,left,right⟩ := canonical width v w pass base window h
    exact left.trans right.symm
  unfold Answers
  apply forall_congr'
  intro p
  exact forall_congr' fun h => by rw [same p h]

theorem minimized {input : Boundary rules} (l : Layout input v src)
    (pass : simulation.check (reader 128#usize v w) src dst m = .ok true) :
    Answers rules 0 w dst :=
  (checked (by decide) pass).mp (raw_answers l)

/-- The target adapter in tagged/build.rs indexes the plain rows at
    FIRST + column. The checker reads just the 94 graphic columns. -/
def graphicView (v : View S (Option U32)) : View S (Option U32) where
  output := v.output
  edge a k := v.edge a (column 0 (UInt8.ofNat (33 + k.val)))

private theorem graphicTrace (q : Usize) (p : Path.Bytes) (valid : p.all Path.graphic) :
    trace (graphicView v) src q (p.map (column 33)) =
    trace v src q (p.map (column 0)) := by
  induction p generalizing q with
  | nil => simp [trace,graphicView]
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    have eq : UInt8.ofNat (33 + (column 33 b).val) = b := by
      have h := valid.1
      simp [Path.graphic, UInt8.le_iff_toNat_le] at h
      rw [show 33 + (column 33 b).val = b.toNat by simp [column]; omega]
      simp
    simp only [List.map_cons,trace]
    cases cell : src.val[q.val]? with
    | none => rfl
    | some row =>
      have step : (graphicView v).edge row (column 33 b) = v.edge row (column 0 b) := by
        simp only [graphicView,eq]
      simp only [Option.bind_eq_bind,Option.bind,step]
      simp only [ih _ valid.2]

theorem projected (plain : Answers rules 0 w dst)
    (pass : simulation.check (reader 94#usize v (graphicView w)) src dst m = .ok true) :
    Answers rules 33 v src := by
  apply (checked (by decide) pass).mpr
  intro p h
  rw [graphicTrace _ p (Path.canonical_of_success h).2.2]
  exact plain p h


/-- Read the checked graph's EOF winner and use the implicit tagged
    semantics for captures. This makes no claim about register emission. -/
def select (rules : Routing.Rules n) (base : Nat) (v : View S (Option U32))
    (src : Slice S) (p : Path.Bytes) (initial : TDFA.Bank) : Option (Routing.Selection n) :=
  (trace v src 0#usize (p.map (column base))).bind fun result =>
    TDFA.Ordered.decideWinner rules initial p (result.2.map (fun i => i.val))

theorem selection {base : Nat} (correct : Answers rules base v src)
    {p : Path.Bytes} (valid : Path.Canonical p) (initial : TDFA.Bank) :
    select rules base v src p initial = some (Routing.select rules p) := by
  obtain ⟨ops,out,h,win⟩ := correct p valid
  simp only [select,h,Option.bind_some,TDFA.Ordered.decide_correct rules initial p _ win]


open GateStudy.Contract GateStudy.Spec.IAP
variable {α Config Program : Type} {project : Config → Input α}
  {env : EmitterProof.Environment Config Program} {config : Config} {files : Files} {program : Program}

/-- Start with a local layout and the actual minimizer's successful
    simulation check. No hypothesis about which route wins is needed. -/
theorem request (accepted : RustAccepted project (EmitterProof.build project env) config files program)
    {read : ReadPattern} (ok : PatternsDefined read (project config))
    (j : HostId (project config))
    (ctx : Context (routeCount (project config) j) (project config).policies.length)
    {p : Path.Bytes} (raw : Path.Bytes) (path : Path.canon raw = some p)
    {input : Boundary (meaning accepted.nix ok j).rules}
    (l : Layout input v src)
    (pass : simulation.check (reader 128#usize v w) src dst m = .ok true)
    (initial : TDFA.Bank) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    let site := meaning accepted.nix ok j
    let native : NativeDecision (project config).policies.length :=
      fun k => authorizeWith (fun _ s =>
        (Predicate.run k.val (provider accepted.nix k) s.slots
          (Predicate.code accepted.nix)).getD false)
    (select site.rules 0 w dst p initial).map (dispatch site ctx native) =
      some (decidePath site ctx raw) := by
  obtain ⟨file,decision⟩ := EmitterProof.request accepted ok j ctx raw p path
  refine ⟨file,?_⟩
  dsimp only
  rw [selection (minimized l pass) (Path.canonical_of_success path).1]
  exact congrArg some decision

#print axioms raw_answers
#print axioms checked
#print axioms minimized
#print axioms projected
#print axioms selection
#print axioms request
end GateStudy.DfaProof
