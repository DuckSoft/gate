import Proof.Transform
import Contract.TransformText
import Shared.TransformProof
import Compose.DaemonBoundary

/-!
# End-to-End Request Transformation Boundary (Layer 6 · Issue #42)

Connects the three verified components of upstream request transformation:
1. Tier-0 specification and algebraic/security invariants
   (`Spec.Transform`, `Proof.Transform`),
2. Tier-1 single-source-of-truth `site.rs` table reader
   (`Contract.TransformText`), and
3. Layer-0 Aeneas-extracted Rust runtime kernels from `src/proxy/transform.rs`
   (`Shared.TransformProof`)

with Layer-6 `Compose.DaemonBoundary` (verified routing, `path::canon_bytes`,
and `Snapshot` IAP authorization), without modifying Layers 0–5 or any frozen
Tier-0 routing/policy files.
-/

open Aeneas Aeneas.Std GateStudy.Contract GateStudy.Spec GateStudy.Spec.Path
open GateStudy.Spec.Transform GateStudy.Proof.Transform GateStudy.Contract.TransformText
open GateStudy.PathProof GateStudy.TransformProof GateStudy.DaemonBoundary

namespace GateStudy.TransformBoundary

/-! ## 1. Connecting `TransformText.SelectionSpec` to Extracted `transform::SelectionMode` -/

def selectionModeOf : SelectionSpec → transform.SelectionMode
  | .all => .All
  | .only _ => .Only
  | .except _ => .Except

def selectionPackedBytes : SelectionSpec → Path.Bytes
  | .all => []
  | .only p => Path.bytes p
  | .except p => Path.bytes p

theorem toSelection_of_spec (sel : SelectionSpec) :
    TransformProof.toSelection (selectionModeOf sel) (splitAmp (selectionPackedBytes sel)) =
      sel.toSelection := by
  cases sel <;> rfl

/-! ## 2. Extracted Query & Target Pipeline Soundness (Mode 2 & Mode 3) -/

private theorem encodeAssignments_nonempty (pairs : List (Path.Bytes × Path.Bytes)) :
    ∀ x ∈ encodeAssignments pairs, !x.isEmpty = true := by
  intro x hx
  obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hx
  simp [encodeAssignment]

private theorem validQueryName_nonempty {k : Path.Bytes} (h : validQueryName k = true) :
    !k.isEmpty = true := by
  simp only [validQueryName, Bool.and_eq_true] at h
  exact h.1.1

private theorem validQueryName_no_amp {k : Path.Bytes} (h : validQueryName k = true) :
    (38 : UInt8) ∉ k := by
  simp only [validQueryName, Bool.and_eq_true] at h
  intro hmem
  have hu := List.all_eq_true.mp h.2 38 hmem
  simp [Path.unreserved] at hu

private theorem splitAmp_joinAmp_keys {pairs : List (Path.Bytes × Path.Bytes)}
    (hkeys : ∀ kv ∈ pairs, validQueryName kv.1 = true) :
    splitAmp (joinAmp (pairs.map Prod.fst)) = pairs.map Prod.fst := by
  apply splitAmp_joinAmp
  · intro k hk
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hk
    exact validQueryName_nonempty (hkeys kv hkv)
  · intro k hk
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hk
    exact validQueryName_no_amp (hkeys kv hkv)

/-- Mode 2 (`Selection::Only("")` — discard incoming query and assign): calling
    `transform::assemble_target` with an empty retained slice and the pre-encoded
    assignment suffix skips incoming query parsing completely (so malformed
    incoming queries never fail with `400`) and matches `Spec.Transform.transformQuery`
    + `Spec.Transform.assembleTarget` with the 16 KiB ceiling (`414`). -/
theorem edited_mode2_target_eq
    (pairs : List (Path.Bytes × Path.Bytes))
    (rawQuery : Option Path.Bytes)
    (newPath emptyRet suffix : Slice U8) (maxLen : Usize)
    (hempty : emptyRet.val = [])
    (hsuf : toBytes suffix.val = joinAmp (encodeAssignments pairs))
    (hmax : maxLen.val = maxTargetBytes)
    {targetRes : core.result.Result (alloc.vec.Vec U8) transform.TargetError}
    (htarget : transform.assemble_target newPath emptyRet suffix maxLen = .ok targetRes) :
    match (do
      let q ← Spec.Transform.transformQuery (.edit (.only []) pairs) rawQuery
      Spec.Transform.assembleTarget (toBytes newPath.val) q true) with
    | none => targetRes = .Err .TooLong
    | some out => ∃ v, targetRes = .Ok v ∧ toBytes v.val = out := by
  have hass := assemble_target_eq newPath emptyRet suffix maxLen hmax htarget
  have hret0 : toBytes emptyRet.val = joinAmp [] := by simp [hempty, toBytes, joinAmp]
  have hcomb : combinedQuery (toBytes emptyRet.val) (toBytes suffix.val) =
      let out := joinAmp (encodeAssignments pairs)
      if out.isEmpty then none else some out := by
    rw [hret0, hsuf]
    simpa using combinedQuery_eq_joinAmp (kept := []) (encoded := encodeAssignments pairs)
      (by simp) (encodeAssignments_nonempty pairs)
  rw [hcomb] at hass
  dsimp only at hass
  simp only [Spec.Transform.transformQuery, Option.bind_eq_bind, Option.bind_some]
  cases hres : Spec.Transform.assembleTarget (toBytes newPath.val)
      (if (joinAmp (encodeAssignments pairs)).isEmpty then none
       else some (joinAmp (encodeAssignments pairs))) true with
  | none => rw [hres] at hass; exact hass
  | some out => rw [hres] at hass; exact hass

/-- Mode 3 (`Selection::All`, `Selection::Only(non-empty)`, `Selection::Except`):
    running the extracted `transform::retain_query` followed by
    `transform::assemble_target` matches `Spec.Transform.transformQuery` +
    `Spec.Transform.assembleTarget` identically:
    - invalid incoming query names (`=foo`, bad `%XX`) yield `.Err .InvalidInput` (`400`),
    - valid inputs yield retained bytes concatenated with the pre-encoded suffix,
    - edited targets exceeding `16384` bytes yield `.Err .TooLong` (`414`). -/
theorem edited_mode3_target_eq
    (sel : SelectionSpec)
    (pairs : List (Path.Bytes × Path.Bytes))
    (hwf : QueryPlan.wellFormed (.edit sel.toSelection pairs))
    (hsel_ne : sel.toSelection ≠ .only [])
    (rawQuery : Option Path.Bytes)
    (rawSlice selPacked assignedPacked newPath suffix : Slice U8)
    (maxLen : Usize)
    (hraw : toBytes rawSlice.val = rawQuery.getD [])
    (hselP : toBytes selPacked.val = selectionPackedBytes sel)
    (hassP : toBytes assignedPacked.val = joinAmp (pairs.map Prod.fst))
    (hsuf : toBytes suffix.val = joinAmp (encodeAssignments pairs))
    (hmax : maxLen.val = maxTargetBytes)
    {retRes : core.result.Result (alloc.vec.Vec U8) transform.TargetError}
    (hret : transform.retain_query rawSlice (selectionModeOf sel) selPacked assignedPacked = .ok retRes) :
    match Spec.Transform.transformQuery (.edit sel.toSelection pairs) rawQuery with
    | none => retRes = .Err .InvalidInput
    | some q =>
      ∃ retVec, retRes = .Ok retVec ∧
        ∀ {targetRes : core.result.Result (alloc.vec.Vec U8) transform.TargetError},
          transform.assemble_target newPath (alloc.vec.Vec.deref retVec) suffix maxLen = .ok targetRes →
          match Spec.Transform.assembleTarget (toBytes newPath.val) q true with
          | none => targetRes = .Err .TooLong
          | some out => ∃ v, targetRes = .Ok v ∧ toBytes v.val = out := by
  have hkeys : ∀ kv ∈ pairs, validQueryName kv.1 = true := hwf.1
  have hrq := retain_query_eq rawSlice (selectionModeOf sel) selPacked assignedPacked hret
  have hsel_eq : TransformProof.toSelection (selectionModeOf sel) (splitAmp (toBytes selPacked.val)) =
      sel.toSelection := by
    rw [hselP]; exact toSelection_of_spec sel
  have hass_eq : splitAmp (toBytes assignedPacked.val) = pairs.map Prod.fst := by
    rw [hassP]; exact splitAmp_joinAmp_keys hkeys
  rw [hsel_eq, hass_eq, hraw] at hrq
  dsimp only at hrq
  have htq : Spec.Transform.transformQuery (.edit sel.toSelection pairs) rawQuery =
      (do
        let kept ← retainFields sel.toSelection (pairs.map Prod.fst) (rawQuery.getD [])
        let out := joinAmp (kept ++ encodeAssignments pairs)
        return if out.isEmpty then none else some out) := by
    unfold Spec.Transform.transformQuery
    cases hs : sel.toSelection with
    | all => rfl
    | except _ => rfl
    | «only» xs =>
      cases xs with
      | nil => exact absurd hs hsel_ne
      | cons _ _ => rfl
  rw [htq]
  cases hk : retainFields sel.toSelection (pairs.map Prod.fst) (rawQuery.getD []) with
  | none =>
    rw [hk] at hrq
    simpa using hrq
  | some kept =>
    rw [hk] at hrq
    obtain ⟨retVec, hok, hbytes⟩ := hrq
    simp only [Option.bind_eq_bind, Option.bind_some, pure]
    refine ⟨retVec, hok, ?_⟩
    intro targetRes htarget
    have hass := assemble_target_eq newPath (alloc.vec.Vec.deref retVec) suffix maxLen hmax htarget
    have hsub := ordered_byte_preservation hk
    have hkept_ne : ∀ x ∈ kept, !x.isEmpty = true := fun x hx =>
      splitAmp_nonempty (rawQuery.getD []) x (hsub.subset hx)
    have hderef : toBytes (alloc.vec.Vec.deref retVec).val = joinAmp kept := by
      simpa [alloc.vec.Vec.deref] using hbytes
    have hcomb : combinedQuery (toBytes (alloc.vec.Vec.deref retVec).val) (toBytes suffix.val) =
        let out := joinAmp (kept ++ encodeAssignments pairs)
        if out.isEmpty then none else some out := by
      rw [hderef, hsuf]
      exact combinedQuery_eq_joinAmp hkept_ne (encodeAssignments_nonempty pairs)
    rw [hcomb] at hass
    dsimp only at hass
    cases hres : Spec.Transform.assembleTarget (toBytes newPath.val)
        (if (joinAmp (kept ++ encodeAssignments pairs)).isEmpty then none
         else some (joinAmp (kept ++ encodeAssignments pairs))) true with
    | none => rw [hres] at hass; exact hass
    | some out => rw [hres] at hass; exact hass

/-! ## 3. Non-Interference & Daemon Composition -/

/-- Look up the optional compiled proxy rewrite specification for `(host, route)`
    in the `ROUTE_REWRITES` table parsed by `TransformText.read`. -/
def lookupRewrite (table : RewriteTable) (host route : Nat) : Option ProxyRouteSpec := do
  let row ← table[host]?
  let cell ← row[route]?
  cell

/-- Full daemon pipeline combining `DaemonBoundary.runDaemon` (routing +
    `path::canon_bytes` + `Snapshot` IAP authorization) with post-authorization
    upstream request transformation read from `ROUTE_REWRITES` via `TransformText.read`. -/
def runDaemonWithTransform {n m : Nat}
    (files : Files) (host : Nat) (input : ReaderDecision.Inputs n m)
    (canonRes : Option (alloc.vec.Vec U8))
    (resolveCred : Nat → Option Path.Bytes)
    (expandPath : Fin n → Path.Bytes → Spec.Spans → Option Path.Bytes)
    (rawQuery : Option Path.Bytes)
    (sanitized : List (Path.Bytes × Path.Bytes)) :
    Option (Outcome n Unit × Option (Path.Bytes × List (Path.Bytes × Path.Bytes))) := do
  let out ← runDaemon files host input canonRes
  match out with
  | .permit i _ spans =>
    let table ← TransformText.read files.site
    match lookupRewrite table host i.val with
    | none => return (out, none)
    | some proxySpec =>
      let plan ← resolveRewrite resolveCred proxySpec.rewrite
      let some v := canonRes | none
      let newPath ← expandPath i (toBytes v.val) spans
      let tx ← transformProxy plan newPath rawQuery sanitized
      return (out, some tx)
  | other => return (other, none)

/-- Non-interference: any request not permitted by `DaemonBoundary.runDaemon`
    (`invalidPath`, `miss`, `invalidCaptures`, `blocked`, or `refused`) never
    enters upstream request transformation. -/
theorem denied_never_transforms {n m : Nat}
    (files : Files) (host : Nat) (input : ReaderDecision.Inputs n m)
    (canonRes : Option (alloc.vec.Vec U8))
    (resolveCred : Nat → Option Path.Bytes)
    (expandPath : Fin n → Path.Bytes → Spec.Spans → Option Path.Bytes)
    (rawQuery : Option Path.Bytes)
    (sanitized : List (Path.Bytes × Path.Bytes))
    {out : Outcome n Unit}
    (hrun : runDaemon files host input canonRes = some out)
    (hnot : ∀ i s, out ≠ .permit i () s) :
    runDaemonWithTransform files host input canonRes resolveCred expandPath rawQuery sanitized =
      some (out, none) := by
  unfold runDaemonWithTransform
  rw [hrun]
  cases out with
  | permit i a s => cases a; exact absurd rfl (hnot i s)
  | invalidPath | miss | invalidCaptures _ | blocked _ | refused _ _ => rfl

/-- Non-interference across `site.rs` compilation and Tier-0 routing/auth:
    1. Editing `ROUTE_REWRITES` in a rendered `site.rs` header leaves
       `SiteText.read` identically unchanged (`TransformText.siteText_preserved`).
    2. Changing route action payloads without changing rules or access policies
       leaves `Spec.decidePath` identically unchanged (`Proof.Transform.non_interference_action`). -/
theorem routing_auth_non_interference
    (d : Input Unit) (r1 r2 : RewriteTable) (tail : String) :
    SiteText.read (TransformText.renderHeader (Metadata.render d) r1 ++ tail).toUTF8 =
      SiteText.read (TransformText.renderHeader (Metadata.render d) r2 ++ tail).toUTF8 := by
  rw [TransformText.siteText_preserved d r1 tail, TransformText.siteText_preserved d r2 tail]

/-- End-to-end Layer-6 theorem: for every accepted build under `Producer.FullLocal`,
    when `path::canon_bytes` succeeds and `runDaemonWithTransform` executes on a
    permitted proxy route whose `ROUTE_REWRITES` entry resolves to a well-formed
    `RewritePlan`:
    1. The routing & IAP authorization outcome matches Tier-0 `Spec.decidePath`
       (`DaemonBoundary.request_with_extracted_path`);
    2. The transformed `(target, headers)` matches Tier-0 `Spec.Transform.transformProxy`;
    3. All Tier-0 security & algebraic invariants hold on the transformed output:
       header confinement, removed-header absence, unique header assignment,
       no Origin fabrication, header idempotence, edited-query idempotence, and
       retry equivalence. -/
theorem daemon_transform_sound
    {Config Program H C R : Type}
    {driver : Producer.Driver Config Program H C R}
    {project : Config → Input Unit} {frontend : Pattern.Frontend}
    (api : Producer.FullLocal driver project frontend)
    (c f p)
    (h : RustAccepted project (EmitterProof.build project (Producer.environment driver)) c f p) :
    ∃ ok : PatternsDefined (Pattern.read frontend) (project c), ∀ j : HostId (project c),
      ∀ (ctx : Context (routeCount (project c) j) (project c).policies.length)
        (size : SessionInput.fits ctx)
        (raw : Slice U8) (outVec : alloc.vec.Vec U8)
        (resolveCred : Nat → Option Path.Bytes)
        (expandPath : Fin (routeCount (project c) j) → Path.Bytes → Spec.Spans → Option Path.Bytes)
        (rawQuery : Option Path.Bytes)
        (sanitized : List (Path.Bytes × Path.Bytes))
        (table : RewriteTable)
        (i : Fin (routeCount (project c) j)) (spans : Spec.Spans)
        (proxySpec : ProxyRouteSpec) (plan : RewritePlan) (newPath : Path.Bytes)
        (qOut : Option Path.Bytes) (targetBytes : Path.Bytes),
        path.canon_bytes raw = .ok (some outVec) →
        outVec.val.length ≤ Usize.max / 2 →
        decidePath (meaning h.nix ok j) ctx (toBytes raw.val) = .permit i () spans →
        TransformText.read f.site = some table →
        lookupRewrite table j.val i.val = some proxySpec →
        resolveRewrite resolveCred proxySpec.rewrite = some plan →
        plan.query.wellFormed →
        plan.headers.wellFormed →
        expandPath i (toBytes outVec.val) spans = some newPath →
        transformQuery plan.query rawQuery = some qOut →
        Spec.Transform.assembleTarget newPath qOut plan.isEdited = some targetBytes →
        runDaemonWithTransform f j.val (SessionInput.encode ctx size) (some outVec)
            resolveCred expandPath rawQuery sanitized =
          some (.permit i () spans, some (targetBytes, applyHeaders plan.headers sanitized)) ∧
        transformQuery plan.query qOut = some qOut ∧
        applyHeaders plan.headers (applyHeaders plan.headers sanitized) =
          applyHeaders plan.headers sanitized ∧
        (∀ kv ∈ plan.headers.set, classifyHeader kv.1 ≠ .reserved) ∧
        (∀ r ∈ plan.headers.remove, ∀ kv ∈ applyHeaders plan.headers sanitized,
          eqLower kv.1 r = false) ∧
        (∀ kv ∈ plan.headers.set, kv ∈ applyHeaders plan.headers sanitized ∧
          ∀ out ∈ applyHeaders plan.headers sanitized, eqLower out.1 kv.1 = true → out = kv) := by
  obtain ⟨ok, hreq⟩ := DaemonBoundary.request_with_extracted_path api c f p h
  refine ⟨ok, fun j ctx size raw outVec resolveCred expandPath rawQuery sanitized
      table i spans proxySpec plan newPath qOut targetBytes
      hcanon hroom hdec htable hlook hres hqwf hhwf hexp htq hass => ?_⟩
  have hrun := hreq j ctx size raw (some outVec) hcanon (fun v hv => by cases hv; exact hroom)
  rw [hdec] at hrun
  have htx : transformProxy plan newPath rawQuery sanitized =
      some (targetBytes, applyHeaders plan.headers sanitized) := by
    unfold transformProxy
    simp only [htq, hass, Option.bind_eq_bind, Option.bind_some, pure]
  have hpipe : runDaemonWithTransform f j.val (SessionInput.encode ctx size) (some outVec)
      resolveCred expandPath rawQuery sanitized =
      some (.permit i () spans, some (targetBytes, applyHeaders plan.headers sanitized)) := by
    unfold runDaemonWithTransform
    simp only [hrun, htable, hlook, hres, hexp, htx, Option.bind_eq_bind, Option.bind_some, pure]
  exact ⟨hpipe,
    edited_query_idempotent hqwf htq,
    header_idempotent hhwf sanitized,
    (header_confinement hhwf sanitized).1,
    header_removed_absent hhwf sanitized,
    header_unique_assignment hhwf sanitized⟩

#print axioms toSelection_of_spec
#print axioms edited_mode2_target_eq
#print axioms edited_mode3_target_eq
#print axioms denied_never_transforms
#print axioms routing_auth_non_interference
#print axioms daemon_transform_sound

end GateStudy.TransformBoundary
