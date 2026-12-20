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

structure ABI (d : Input α) (cs : Slice resolved.Client) (rs : Slice input.NativeV1) : Prop where
  clients : List.Forall₂ ClientData cs.val d.clients
  inputs : Rows 0 d.policies rs.val

/-! ### Stage P1: Single-pass resolution of all native policies -/

private def ResolvesRow (cs : Slice resolved.Client) (row : input.NativeV1) (a : Native.Arm) : Prop :=
  ∃ rp, resolve.one writer cs row = .ok (some rp) ∧ decodeArm rp = a

private theorem client_names {cs : List resolved.Client} {clients : List Client}
    (data : List.Forall₂ ClientData cs clients) :
    cs.map (decode ∘ resolved.Client.name) = clients.map (·.schema.registration) := by
  induction data with
  | nil => rfl
  | cons h _ ih => simp [h.registration, ih]

private theorem resolve_row {cs : Slice resolved.Client}
    (clients : List.Forall₂ ClientData cs.val d.clients) (row : input.NativeV1)
    {x : Condition Allow} (cond : ConditionData row.condition x)
    (i : Fin d.clients.length) (idx : i.val = d.providers.idxOf (decode row.provider))
    {test : Condition Policy.Expr}
    (linkage : lower (d.clients.get i) (named x) = some test) :
    ResolvesRow cs row ⟨row.id.val, i.val, test⟩ := by
  have names : cs.val.map (decode ∘ resolved.Client.name) = d.providers := client_names clients
  have found : decode row.provider ∈ cs.val.map (decode ∘ resolved.Client.name) := by
    rw [names, ← List.idxOf_lt_length_iff, ← idx]
    simp [Input.providers]
  obtain ⟨j, done, val⟩ := find_client_correct cs row.provider found
  rw [names, ← idx] at val
  have hi : i.val < cs.val.length := by rw [clients.length_eq]; exact i.isLt
  have read : Slice.index_usize cs j = .ok (cs.val[i.val]) := by
    apply read_at
    rw [val, List.getElem?_eq_getElem hi]
  have data : ClientData cs.val[i.val] (d.clients.get i) := clients.get hi i.isLt
  generalize h : row.condition = raw at cond
  cases cond with
  | login =>
    cases linkage
    refine ⟨⟨row.id, j, .LoginOnly⟩, ?_, by simp [decodeArm, decodeCondition, val]⟩
    simp [resolve.one, done, read, h]
  | require rep =>
    simp only [named, lower, Option.map_eq_some_iff] at linkage
    obtain ⟨a, resolved, rfl⟩ := linkage
    obtain ⟨re, run, dec⟩ := resolve_expr_correct data rep resolved
    refine ⟨⟨row.id, j, .Require re⟩, ?_, by simp [decodeArm, decodeCondition, val, dec]⟩
    simp [resolve.one, done, read, h, run]

def Linked (wf : NixValid d) (p : PolicyDecl) (r : Option Native.Row) :=
  ∃ valid : ValidPolicy d p.kind, r = linkKind wf p.kind valid

theorem linked_all (wf : NixValid d) :
    List.Forall₂ (Linked wf) d.policies (table wf) := by
  refine List.forall₂_of_length_eq_of_get (by simp [table]) ?_
  intro i h h'
  simp only [table, List.get_eq_getElem, List.getElem_ofFn, link]
  exact ⟨_, rfl⟩

private theorem all_resolved (wf : NixValid d) {cs : Slice resolved.Client}
    (clients : List.Forall₂ ClientData cs.val d.clients)
    {i ps rs t} (data : Rows i ps rs) (links : List.Forall₂ (Linked wf) ps t) :
    List.Forall₂ (ResolvesRow cs) rs (Native.arms t i) := by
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
      exact .cons (resolve_row clients row cond j rfl
        (binding _ (wf.clients _ (d.clients.get_mem j)) _
          (ok.2 _ (d.clients.get_mem j) (provider_name _ ok.1))).linked) (ih tail)

private theorem all_from_correct {cs : Slice resolved.Client} (rs : Slice input.NativeV1)
    (i : Usize) (acc : alloc.vec.Vec resolved.ResolvedPolicy)
    {rows : List input.NativeV1} {arms : List Native.Arm}
    (pair : List.Forall₂ (ResolvesRow cs) rows arms)
    (suffix : rs.val.drop i.val = rows)
    (lenAcc : acc.val.length = i.val) :
    ∃ out, resolve.all_from writer cs rs i acc = .ok (true, out) ∧
      out.val.map decodeArm = acc.val.map decodeArm ++ arms := by
  induction pair generalizing i acc with
  | nil =>
    have ge : i >= rs.len := by
      have stop := List.drop_eq_nil_iff.mp suffix
      simpa [Slice.len] using stop
    rw [resolve.all_from.eq_def]
    exact ⟨acc, by simp [ge], by simp⟩
  | @cons row a rows arms head _ ih =>
    have at_i : rs.val[i.val]? = some row := by
      have e : (rs.val.drop i.val)[0]? = some row := by rw [suffix]; rfl
      simpa only [List.getElem?_drop, Nat.add_zero] using e
    have valid : i.val < rs.val.length := List.getElem?_eq_some_iff.mp at_i |>.choose
    have not_ge : ¬ (i >= rs.len) := by
      intro h
      have : rs.val.length ≤ i.val := by simpa using h
      omega
    obtain ⟨rp, runOne, decOne⟩ := head
    have cap : acc.val.length < Usize.max := by
      have hmax := rs.property
      omega
    have push_ok : ∃ acc', alloc.vec.Vec.push acc rp = .ok acc' ∧ acc'.val = acc.val ++ [rp] := by
      simp only [alloc.vec.Vec.push]
      have hcond : acc.val.length + 1 ≤ Usize.max := by omega
      simp [hcond]
    obtain ⟨acc', pushed, accVal⟩ := push_ok
    obtain ⟨j, next, step⟩ := advance valid
    have more : rs.val.drop j.val = rows := by
      rw [step, ← List.drop_drop, suffix]; rfl
    have lenNext : acc'.val.length = j.val := by
      rw [accVal, List.length_append, List.length_singleton, lenAcc, step]
    obtain ⟨out, runRest, decRest⟩ := ih j acc' more lenNext
    rw [resolve.all_from.eq_def]
    refine ⟨out, ?_, ?_⟩
    · simp [not_ge, read_at at_i, runOne, pushed, next, runRest]
    · rw [decRest, accVal, List.map_append, List.map_singleton, decOne, List.append_assoc]
      rfl

/-- Stage P1 theorem: single-pass Rust resolution agrees with the independent
    named Lean reference `Contract.generate`. -/
theorem resolve_all_correct (wf : NixValid d) {cs : Slice resolved.Client}
    {rs : Slice input.NativeV1} (abi : ABI d cs rs) :
    ∃ vec, resolve.all writer cs rs = .ok (some vec) ∧
      vec.val.map decodeArm = generate wf := by
  have pair : List.Forall₂ (ResolvesRow cs) rs.val (generate wf) :=
    all_resolved wf abi.clients abi.inputs (linked_all wf)
  obtain ⟨out, done, dec⟩ := all_from_correct rs 0#usize (alloc.vec.Vec.new _) pair (by simp) (by simp)
  exact ⟨out, by simp [resolve.all, done], by simpa [alloc.vec.Vec.new] using dec⟩

/-! ### Stage P2: Pure emission from resolved policies (no lookups or client schema) -/

private theorem emit_arm_correct (row : resolved.ResolvedPolicy) (out : String) :
    emitter.arm writer out row = .ok (out ++ Native.armSource (decodeArm row)) := by
  have left : String.singleton '(' = "(" := rfl
  cases h : row.condition with
  | LoginOnly =>
    simp [emitter.arm, emitter.condition, h, decodeArm, decodeCondition,
      Native.armSource, -String.append_singleton, left, String.append_assoc]
    rfl
  | Require re =>
    simp [emitter.arm, emitter.condition, h, emit_expr_correct, decodeArm, decodeCondition,
      Native.armSource, -String.append_singleton, left, String.append_assoc]
    rfl

private theorem emit_rows_correct (policies : Slice resolved.ResolvedPolicy)
    (i : Usize) (out : String) (tail : List resolved.ResolvedPolicy)
    (suffix : policies.val.drop i.val = tail) :
    emitter.rows writer out policies i =
      .ok (out ++ String.join ((tail.map decodeArm).map Native.armSource)) := by
  induction tail generalizing i out with
  | nil =>
    rw [emitter.rows.eq_def]
    have stop := List.drop_eq_nil_iff.mp suffix
    simp [Nat.not_lt.mpr stop]
  | cons row rest ih =>
    have at_i : policies.val[i.val]? = some row := by
      have e : (policies.val.drop i.val)[0]? = some row := by rw [suffix]; rfl
      simpa only [List.getElem?_drop, Nat.add_zero] using e
    have valid : i.val < policies.val.length := List.getElem?_eq_some_iff.mp at_i |>.choose
    obtain ⟨j, next, step⟩ := advance valid
    have more : policies.val.drop j.val = rest := by
      rw [step, ← List.drop_drop, suffix]; rfl
    rw [emitter.rows.eq_def]
    simp [valid, read_at at_i, emit_arm_correct, next, ih j _ more, String.append_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Stage P2 theorem: emission from any resolved slice prints byte-for-byte
    `Native.render`, unconditionally with zero lookup or schema premises. -/
theorem emit_module_correct (policies : Slice resolved.ResolvedPolicy) :
    emitter.module writer "" policies = .ok (Native.render (policies.val.map decodeArm)) := by
  have loop := fun out => emit_rows_correct policies 0#usize out policies.val (by simp)
  have empty : policies.val = [] ↔ policies.val.map decodeArm = [] := by simp
  simp only [emitter.module, out_text, decode_toStr, bind_ok, String.empty_append,
    core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff, empty,
    loop, Native.render, Native.moduleSource]
  cases policies.val.map decodeArm <;> simp [Native.emptyModule, Native.interface,
    Native.matchHeader, Native.matchFooter, String.append_assoc]

/-- Composed Stage P1 + Stage P2 theorem: single-pass resolution followed by
    pure resolved-IR emission produces byte-for-byte `Native.render (generate wf)`. -/
theorem module_correct (wf : NixValid d) {cs : Slice resolved.Client}
    {rs : Slice input.NativeV1} (abi : ABI d cs rs) :
    ∃ vec, resolve.all writer cs rs = .ok (some vec) ∧
      vec.val.map decodeArm = generate wf ∧
      emitter.module writer "" (alloc.vec.Vec.deref vec) = .ok (Native.render (generate wf)) := by
  obtain ⟨vec, hres, hdec⟩ := resolve_all_correct wf abi
  have hemit := emit_module_correct (alloc.vec.Vec.deref vec)
  have hval : (alloc.vec.Vec.deref vec).val = vec.val := by simp [alloc.vec.Vec.deref]
  rw [hval, hdec] at hemit
  exact ⟨vec, hres, hdec, hemit⟩

end GateStudy.EmitterProof
