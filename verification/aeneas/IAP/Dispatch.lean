import IAP.Expression

open Aeneas Aeneas.Std generator
open GateStudy.Loops
open GateStudy.Spec.IAP GateStudy.Contract

namespace GateStudy.EmitterProof

inductive ConditionData : input.Condition → Condition Allow → Prop where
  | login : ConditionData .LoginOnly .loginOnly
  | require {e x} (rep : Encodes e x) : ConditionData (.Require e) (.require x)

/-- Original declarations as supplied by Nix. Forward policies occupy
    an ID but there is no NativeV1 for them. No compiled slot, predicate,
    provider index, or generated source occurs in this relation. -/
inductive Rows : Nat → List PolicyDecl → List input.NativeV1 → Prop where
  | nil {i} : Rows i [] []
  | forward {i ps rows} (n : String) (tail : Rows (i+1) ps rows) :
      Rows i (⟨n, .forward⟩ :: ps) rows
  | oidc {i ps rows} (row : input.NativeV1) {x : Condition Allow}
      (id : row.id.val = i) (cond : ConditionData row.condition x)
      (tail : Rows (i+1) ps rows) :
      Rows i (⟨decode row.name, .oidc (decode row.provider) x⟩ :: ps) (row :: rows)

variable {α : Type} {d : Input α}

structure ABI (d : Input α) (cs : Slice emitter.Client) (rs : Slice input.NativeV1) : Prop where
  clients : List.Forall₂ ClientData cs.val d.clients
  inputs : Rows 0 d.policies rs.val

private def PrintsArm (cs : Slice emitter.Client) (row : input.NativeV1) (a : Native.Arm) : Prop :=
  ∀ out, emitter.arm writer out cs row = .ok (out ++ Native.armSource a)

private theorem client_names {cs : List emitter.Client} {clients : List Client}
    (data : List.Forall₂ ClientData cs clients) :
    cs.map (decode ∘ emitter.Client.name) = clients.map (·.schema.registration) := by
  induction data with
  | nil => rfl
  | cons h _ ih => simp [h.registration, ih]

private theorem print_arm {cs : Slice emitter.Client}
    (clients : List.Forall₂ ClientData cs.val d.clients) (row : input.NativeV1)
    {x : Condition Allow} (cond : ConditionData row.condition x)
    (i : Fin d.clients.length) (idx : i.val = d.providers.idxOf (decode row.provider))
    {test : Condition Policy.Expr}
    (linkage : lower (d.clients.get i) (named x) = some test) :
    PrintsArm cs row ⟨row.id.val, i.val, test⟩ := by
  intro out
  have names : cs.val.map (decode ∘ emitter.Client.name) = d.providers := client_names clients
  have found : decode row.provider ∈ cs.val.map (decode ∘ emitter.Client.name) := by
    rw [names, ← List.idxOf_lt_length_iff, ← idx]
    simp [Input.providers]
  obtain ⟨j, done, val⟩ := index_correct emitter.Client.Insts.GeneratorEmitterNamed
    emitter.Client.name (fun _ => rfl) cs row.provider found
  rw [names, ← idx] at val
  have hi : i.val < cs.val.length := by rw [clients.length_eq]; exact i.isLt
  have read : Slice.index_usize cs j = .ok (cs.val[i.val]) := by
    apply read_at
    rw [val, List.getElem?_eq_getElem hi]
  have data : ClientData cs.val[i.val] (d.clients.get i) := clients.get hi i.isLt
  have left : String.singleton '(' = "(" := rfl
  generalize h : row.condition = raw at cond
  cases cond with
  | login =>
    cases linkage
    simp [emitter.arm, h, done, read, val, Native.armSource, -String.append_singleton,
      left, String.append_assoc]
    rfl
  | require rep =>
    simp only [named, lower, Option.map_eq_some_iff] at linkage
    obtain ⟨a, resolved, rfl⟩ := linkage
    have expr := expression_correct data rep resolved none
    simp [emitter.arm, h, done, read, val, Native.armSource, -String.append_singleton,
      left, expr, String.append_assoc]
    rfl

private def Linked (wf : NixValid d) (p : PolicyDecl) (r : Option Native.Row) :=
  ∃ valid : ValidPolicy d p.kind, r = linkKind wf p.kind valid

private theorem linked_all (wf : NixValid d) :
    List.Forall₂ (Linked wf) d.policies (table wf) := by
  refine List.forall₂_of_length_eq_of_get (by simp [table]) ?_
  intro i h h'
  simp only [table, List.get_eq_getElem, List.getElem_ofFn, link]
  exact ⟨_, rfl⟩

private theorem all_arms (wf : NixValid d) {cs : Slice emitter.Client}
    (clients : List.Forall₂ ClientData cs.val d.clients)
    {i ps rs t} (data : Rows i ps rs) (links : List.Forall₂ (Linked wf) ps t) :
    List.Forall₂ (PrintsArm cs) rs (Native.arms t i) := by
  induction data generalizing t with
  | nil => cases links; exact .nil
  | forward n _ ih =>
    cases links with
    | cons head tail =>
      obtain ⟨ok, rfl⟩ := head
      exact ih tail
  | oidc row id cond _ ih =>
    cases links with
    | cons head tail =>
      obtain ⟨ok, rfl⟩ := head
      have bound := List.idxOf_lt_length_iff.mpr ok.1
      let j : Fin d.clients.length :=
        ⟨d.providers.idxOf (decode row.provider), by simpa [Input.providers] using bound⟩
      subst_vars
      exact .cons (print_arm clients row cond j rfl
        (binding _ (wf.clients _ (d.clients.get_mem j)) _
          (ok.2 _ (d.clients.get_mem j) (provider_name _ ok.1))).linked) (ih tail)

private theorem rows_loop {cs : Slice emitter.Client} (rs : Slice input.NativeV1)
    (i : Usize) (out : String) {rows : List input.NativeV1} {arms : List Native.Arm}
    (pair : List.Forall₂ (PrintsArm cs) rows arms) (suffix : rs.val.drop i.val = rows) :
    emitter.rows_loop writer input.NativeV1.Insts.GeneratorEmitterRowClient out cs rs i =
      .ok (out ++ String.join (arms.map Native.armSource)) := by
  induction pair generalizing i out with
  | nil =>
    rw [emitter.rows_loop.eq_def]
    have stop := List.drop_eq_nil_iff.mp suffix
    simp [Nat.not_lt.mpr stop]
  | @cons row a rows arms head _ ih =>
    have at_i : rs.val[i.val]? = some row := by
      have e : (rs.val.drop i.val)[0]? = some row := by rw [suffix]; rfl
      simpa only [List.getElem?_drop, Nat.add_zero] using e
    have valid : i.val < rs.val.length := List.getElem?_eq_some_iff.mp at_i |>.choose
    obtain ⟨j, next, step⟩ := advance valid
    have more : rs.val.drop j.val = rows := by
      rw [step, ← List.drop_drop, suffix]; rfl
    have emit : input.NativeV1.Insts.GeneratorEmitterRowClient.write writer row out cs =
        .ok (out ++ Native.armSource a) := head out
    rw [emitter.rows_loop.eq_def]
    simp [valid, read_at at_i, input.NativeV1.Insts.GeneratorEmitterRowClient,
      emit, next, ih j _ more, String.append_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Byte-for-byte agreement for the entire module. The premise is solely
    the source ABI. The validator may reject but never supplies code. -/
theorem module_correct (wf : NixValid d) {cs : Slice emitter.Client} {rs : Slice input.NativeV1}
    (abi : ABI d cs rs) :
    emitter.module writer "" cs rs = .ok (Native.render (generate wf)) := by
  have pair : List.Forall₂ (PrintsArm cs) rs.val (generate wf) :=
    all_arms wf abi.clients abi.inputs (linked_all wf)
  have loop := fun out => rows_loop rs 0#usize out pair (by simp)
  have empty : rs.val = [] ↔ generate wf = [] := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, pair.length_eq]
  simp only [emitter.module, out_text, decode_toStr, bind_ok, String.empty_append,
    core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff, empty,
    emitter.rows, loop, Native.render, Native.moduleSource]
  cases generate wf <;> simp [Native.emptyModule,Native.interface,Native.matchHeader,
    Native.matchFooter,String.append_assoc]

end GateStudy.EmitterProof
