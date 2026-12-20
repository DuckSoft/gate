import Shared.PathProof
import Shared.BoundsProof
import Compose.MachineRequest

/-!
# Daemon Call-Site Verification & Irreducible TCB Boundary

Connects the extracted daemon runtime entry points:
- `src/routing/path.rs::canon_bytes` (`Shared/PathProof.lean`),
- `src/routing/bounds.rs::{check_spans, check_route_id, check_group_slot}`
  (`Shared/BoundsProof.lean`), and
- `src/policy.rs::Snapshot::{subject, contains}` (`IAP/ReaderProof.lean`)

directly to the full source-level and compiled-program decision theorems
(`MachineRequest.fullRequests` and `Producer.fullUniversal`).

The `compiled_program` theorem explicitly pairs the verified Rust compiler +
daemon logic with the irreducible backend boundary `FilesProof.Implements`
(`rustc`, LLVM, Pingora/OS/crypto runtime).
-/

open Aeneas Aeneas.Std GateStudy.Contract GateStudy.Spec GateStudy.DecisionProof
open GateStudy.FilesProof GateStudy.ReaderDecision GateStudy.PathProof GateStudy.BoundsProof

namespace GateStudy.DaemonBoundary

variable {α Config Program H C R : Type} {n m : Nat}

/-- Request evaluation using the extracted Rust `path::canon_bytes` result
    together with machine-sized selector execution and extracted `Snapshot`
    policy evaluation. -/
def serveDaemon (select : Path.Bytes → Option (Routing.Selection n))
    (b : Metadata.Bindings n m α) (guards : Fin n → Bool)
    (authorize : Access m → Option IAP.Decision)
    (canonRes : Option (alloc.vec.Vec U8)) : Option (Outcome n α) := do
  let some v := canonRes | return .invalidPath
  match ← select (toBytes v.val) with
  | .miss => return .miss
  | .invalid i => return .invalidCaptures i
  | .hit i spans =>
    if !guards i then return .blocked i
    let (acc, action) := b.routes i
    let d ← authorize acc
    return if d = .allowed then .permit i action spans else .refused i d

/-- End-to-end daemon request pipeline using the extracted `path::canon_bytes`
    result, `SiteText.read`, machine-sized selector execution, and extracted
    `Snapshot` claim reads. -/
def runDaemon (files : Files) (host : Nat) (input : Inputs n m)
    (canonRes : Option (alloc.vec.Vec U8)) : Option (Outcome n Unit) :=
  match (decoder SiteText.read).selector files host,
      (decoder SiteText.read).bindings files host n m with
  | some a, some b =>
    serveDaemon (MachineRequest.select a n) b input.guards (authorize files.policies input b) canonRes
  | _, _ => none

private theorem serveDaemon_eq_serveWith
    (select : Path.Bytes → Option (Routing.Selection n))
    (b : Metadata.Bindings n m α) (guards : Fin n → Bool)
    (authorize : Access m → Option IAP.Decision)
    (raw : Slice U8) (canonRes : Option (alloc.vec.Vec U8))
    (hcanon : path.canon_bytes raw = .ok canonRes) :
    serveDaemon select b guards authorize canonRes =
      serveWith select b guards authorize (toBytes raw.val) := by
  have heq := canon_bytes_eq raw canonRes hcanon
  unfold serveDaemon serveWith
  cases canonRes with
  | none =>
    have hnone : Path.canon (toBytes raw.val) = none := by simpa using heq.symm
    simp only [hnone]
  | some v =>
    have hsome : Path.canon (toBytes raw.val) = some (toBytes v.val) := by simpa using heq.symm
    simp only [hsome]
    rfl

/-- Every accepted build under `Producer.FullLocal` preserves ordinary request
    decisions when the daemon calls the extracted `src/routing/path.rs::canon_bytes`,
    machine-sized compiled selectors, and extracted `src/policy.rs::Snapshot`
    methods. -/
theorem request_with_extracted_path
    {driver : Producer.Driver Config Program H C R}
    {project : Config → Input Unit} {frontend : Pattern.Frontend}
    (api : Producer.FullLocal driver project frontend)
    (c f p)
    (h : RustAccepted project (EmitterProof.build project (Producer.environment driver)) c f p) :
    ∃ ok : PatternsDefined (Pattern.read frontend) (project c), ∀ j : HostId (project c),
      ∀ (ctx : Context (routeCount (project c) j) (project c).policies.length)
        (size : SessionInput.fits ctx)
        (raw : Slice U8) (canonRes : Option (alloc.vec.Vec U8)),
        path.canon_bytes raw = .ok canonRes →
        (∀ v, canonRes = some v → v.val.length ≤ Usize.max / 2) →
        runDaemon f j.val (SessionInput.encode ctx size) canonRes =
          some (decidePath (meaning h.nix ok j) ctx (toBytes raw.val)) := by
  obtain ⟨ok, hreq⟩ := MachineRequest.fullRequests api c f p h
  refine ⟨ok, fun j ctx size raw canonRes hcanon hroom => ?_⟩
  have hfits : MachineRequest.fits (toBytes raw.val) := by
    intro out hout
    have heq := canon_bytes_eq raw canonRes hcanon
    rw [hout] at heq
    cases canonRes with
    | none => simp at heq
    | some v =>
      have hlen : out.length = v.val.length := by
        have hv : toBytes v.val = out := Option.some.inj (by simpa using heq)
        rw [← hv]; simp [toBytes]
      rw [hlen]
      exact hroom v rfl
  have hmain := hreq j ctx size (toBytes raw.val) hfits
  rw [← hmain]
  unfold runDaemon MachineRequest.run
  cases (decoder SiteText.read).selector f j.val with
  | none => rfl
  | some a =>
    cases (decoder SiteText.read).bindings f j.val (routeCount (project c) j) (project c).policies.length with
    | none => rfl
    | some b =>
      exact serveDaemon_eq_serveWith (MachineRequest.select a (routeCount (project c) j))
        b (SessionInput.encode ctx size).guards
        (authorize f.policies (SessionInput.encode ctx size) b) raw canonRes hcanon

/-- Runtime guard soundness for the daemon routing and capture call sites
    (`src/routing.rs::RouteTable::select` and `src/routing/captures.rs::Captures::new`):
    when `path::canon_bytes`, `bounds::check_route_id`, `bounds::check_spans`,
    and `bounds::check_group_slot` succeed, the path is canonical printable ASCII,
    the route index is in range, every capture span decodes to a valid
    `Spec.Regex.Valid` interval inside the path, and every template group lookup
    is in bounds. -/
theorem selector_guards
    {raw : Slice U8} {out : alloc.vec.Vec U8}
    {id : U32} {routeCount : Usize}
    {spans : Slice (Usize × Usize)} {slot : Usize}
    (hpath : path.canon_bytes raw = .ok (some out))
    (hroute : bounds.check_route_id id routeCount = .ok true)
    (hspans : bounds.check_spans (alloc.vec.Vec.deref out).len spans = .ok true)
    (hslot : bounds.check_group_slot slot spans.len = .ok true) :
    Path.Canonical (toBytes out.val) ∧
    (toBytes out.val).all Path.graphic = true ∧
    id.val < routeCount.val ∧
    (∀ ab ∈ spans.val, ∀ g, g ≠ 0 → Spec.Regex.Valid out.val.length g (decodeSpan ab)) ∧
    slot.val < spans.val.length := by
  have hcan := canon_bytes_canonical raw out hpath
  have hid := (check_route_id_iff id routeCount true hroute).mp rfl
  have hsl := (check_group_slot_iff slot spans.len true hslot).mp rfl
  have hsp := check_spans_valid (alloc.vec.Vec.deref out).len spans hspans
  have hlen : (alloc.vec.Vec.deref out).len.val = out.val.length := by
    simp [Slice.len, alloc.vec.Vec.deref]
  refine ⟨hcan.1, hcan.2.2, hid, ?_, by simpa [Slice.len] using hsl⟩
  intro ab hab g hg
  rw [← hlen]
  exact hsp ab hab g hg

/-- Universal compiled-program theorem making the irreducible `rustc`/LLVM
    backend assumption (`FilesProof.Implements SiteText.read driver.rustc run`)
    explicit alongside the verified Nix-to-Rust compiler (`Producer.FullLocal`). -/
theorem compiled_program
    {driver : Producer.Driver Config Program H C R}
    {project : Config → Input Unit} {frontend : Pattern.Frontend}
    {exports : Config → Prop} {run : Execution Unit Program}
    (nix : ∀ c, exports c → NixValid (project c))
    (api : Producer.FullLocal driver project frontend)
    (backend : FilesProof.Implements SiteText.read driver.rustc run) :
    Universal exports project (Pattern.read frontend)
      (EmitterProof.build project (Producer.environment driver)) run :=
  Producer.fullUniversal nix api backend

#print axioms request_with_extracted_path
#print axioms selector_guards
#print axioms compiled_program

end GateStudy.DaemonBoundary
