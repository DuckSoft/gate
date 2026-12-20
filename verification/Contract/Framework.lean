import Contract.Compiler
import Contract.Metadata
import Contract.Predicate
import Proof.Composition

/-!
# Compiler Module Framework and Boundary Contracts (Step 0)

This module separates Gate's frozen decision kernel (`Spec.*`, `Contract.Input`,
`Contract.Rust`, `Contract.Link`, `Contract.Compiler`) from the evolving
build-host compiler (`gate-codegen`) and backend execution layers.

Every compiler stage interacts only through explicit, proof-carrying boundaries:
1. **Policy pipeline:** resolves named declarations once into a typed IR, then
   feeds both native emission and diagnostic tape generation from that IR.
   A new Nix policy shorthand proves only a local translation lemma to reuse
   every kernel, emitter, monotonicity, and dispatch theorem unchanged.
2. **Paired host routes:** each route carries its matcher, exclusions, and
   optional action template in one record, eliminating separate parallel-slice
   alignment obligations.
3. **Translation-validated routing optimizations:** untrusted optimization passes
   pair with locally sound Boolean validators. Optional passes retain the last
   verified machine on budget exhaustion or rejection; required passes fail
   closed and never treat an inconclusive result as acceptance.
4. **Merged compiler composition:** one policy pipeline and one host routing
   pipeline compose with site metadata and backend execution to discharge
   `Contract.CodegenCorrect` and `Contract.Universal`.
-/
namespace GateStudy.Contract.Framework
open GateStudy.Policy GateStudy.Spec GateStudy.Spec.IAP GateStudy.Contract

/-! ## 1. Policy Pipeline & Shorthand Extensibility -/

/-- Stage P1: single-pass resolution from Nix-valid declarations to a typed
    intermediate representation `IR` carrying policy IDs, provider IDs, and
    claim slot indices. The independent Lean reference remains over named
    declarations (`Contract.table`, `Contract.generate`) so a shared resolution
    error stays detectable. -/
structure PolicyFrontend (α IR : Type) where
  resolve : (d : Input α) → NixValid d → IR
  eval : IR → Nat → Nat → Snapshot → Bool
  reads : IR → Nat → Nat → Snapshot → List Atom
  eval_sound : ∀ {d : Input α} (wf : NixValid d) (id client : Nat) (s : Snapshot),
    eval (resolve d wf) id client s = Native.run id client s (generate wf)
  reads_sound : ∀ {d : Input α} (wf : NixValid d) (id client : Nat) (s : Snapshot),
    reads (resolve d wf) id client s =
      Predicate.observed s client (Native.lookup (table wf) id)

/-- Stage P2: target backend consuming only the resolved policy IR (never
    re-resolving provider or claim names). Both native Rust emission and the
    diagnostic comparison tape instantiate this boundary. -/
structure PolicyEmitter {α IR : Type} (front : PolicyFrontend α IR) (Target : Type) where
  emit : IR → Target
  eval : Target → Nat → Nat → Snapshot → Option Bool
  reads : Target → Nat → Nat → Snapshot → List Atom
  eval_agrees : ∀ (ir : IR) (id client : Nat) (s : Snapshot),
    eval (emit ir) id client s = some (front.eval ir id client s)
  reads_agrees : ∀ (ir : IR) (id client : Nat) (s : Snapshot),
    reads (emit ir) id client s = front.reads ir id client s

/-- Composing a sound single-pass resolver with any emitter over its resolved IR
    preserves both Boolean decisions and short-circuit claim reads for every
    policy ID, provider ID, and snapshot (including forwardAuth gaps and
    unknown IDs). -/
theorem policy_pipeline_correct {α IR Target : Type}
    (front : PolicyFrontend α IR) (back : PolicyEmitter front Target)
    {d : Input α} (wf : NixValid d) (id client : Nat) (s : Snapshot) :
    let out := back.emit (front.resolve d wf)
    back.eval out id client s = some (Native.run id client s (generate wf)) ∧
    back.reads out id client s = Predicate.observed s client (Native.lookup (table wf) id) :=
  ⟨(back.eval_agrees _ id client s).trans (congrArg some (front.eval_sound wf id client s)),
   (back.reads_agrees _ id client s).trans (front.reads_sound wf id client s)⟩

/-- Named evaluation of a condition (used to state surface-shorthand preservation). -/
def evalCondition (c : Client) (s : Session) : Condition Named → Bool
  | .loginOnly => true
  | .require p => evalNamed c s p

/-- A new Nix policy shorthand `Surface` needs only a local translation into
    `Condition Allow` preserving `allowed` and named semantics. All kernel,
    compiler, monotonicity, and dispatch theorems apply unchanged. -/
structure PolicyShorthand (Surface : Type) where
  valid : Client → Surface → Prop
  eval : Client → Session → Surface → Bool
  desugar : Surface → Condition Allow
  desugar_valid : ∀ c x, valid c x → allowed c (desugar x)
  desugar_eval : ∀ c s x, valid c x →
    eval c s x = evalCondition c s (named (desugar x))

/-- Reusing the kernel and policy pipeline for any new policy shorthand without
    modifying `Spec`, `Contract`, or emitter proofs. -/
theorem shorthand_reuses_pipeline {α IR Target Surface : Type}
    (S : PolicyShorthand Surface)
    (front : PolicyFrontend α IR) (back : PolicyEmitter front Target)
    {d : Input α} (wf : NixValid d) (i : Index d)
    {key : String} {surf : Surface}
    (atPolicy : (d.policies.get i).kind = .oidc key (S.desugar surf))
    (ok : ∀ c ∈ d.clients, c.schema.registration = key → S.valid c surf) :
    ∃ c ∈ d.clients, c.schema.registration = key ∧
      ∀ client (s : Session), s.schema = c.schema →
        back.eval (back.emit (front.resolve d wf)) i.val client s.slots =
          some (client == d.providers.idxOf key && S.eval c s surf) := by
  obtain ⟨c, mem, reg, agrees⟩ := generate_oidc wf i atPolicy
  refine ⟨c, mem, reg, ?_⟩
  intro client s same
  have pipe := (policy_pipeline_correct front back wf i.val client s.slots).1
  rw [pipe, agrees client s same, S.desugar_eval c s surf (ok c mem reg)]
  cases named (S.desugar surf) <;> rfl

/-- Any policy shorthand automatically inherits positive monotonicity over
    normalized claim snapshots. -/
theorem shorthand_monotonic {Surface : Type} (S : PolicyShorthand Surface)
    {c : Client} {surf : Surface} (h : S.valid c surf)
    {s t : Session} (sub : s.subject = t.subject) (inc : Subset s.values t.values)
    (allow : S.eval c s surf = true) : S.eval c t surf = true := by
  rw [S.desugar_eval c s surf h] at allow
  rw [S.desugar_eval c t surf h]
  cases e : named (S.desugar surf) with
  | loginOnly => rfl
  | require p =>
    rw [e] at allow
    exact positive_named c s t sub inc p allow

/-! ## 2. Paired Host Route Records (Step 2 Boundary) -/

/-- One route record pairing matcher, raw-prefix exclusions, and optional action
    template. Passing `&[HostRoute]` instead of parallel `(rules, templates)`
    slices eliminates the separate length/alignment proof obligation. -/
structure HostRoute where
  matcher : Matcher
  exclusions : List String
  template : Option String

/-- Complete host-level routing input passed from `build.rs` to `gate-codegen`. -/
structure HostSpec where
  name : String
  routes : List HostRoute
  tablePrefixes : List String

def HostRoute.ofDecl {α : Type} (r : RouteDecl α) : HostRoute :=
  ⟨r.matcher, r.exclusions, r.replacement⟩

def HostSpec.ofHost {α : Type} (h : Host α) : HostSpec :=
  ⟨h.name, h.routes.map HostRoute.ofDecl, h.tablePrefixes⟩

theorem HostSpec.ofHost_length {α : Type} (h : Host α) :
    (HostSpec.ofHost h).routes.length = h.routes.length := by
  simp [HostSpec.ofHost]

theorem HostSpec.ofHost_get {α : Type} (h : Host α) (i : Fin h.routes.length) :
    (HostSpec.ofHost h).routes[i.val]'(by simp [HostSpec.ofHost]) =
      HostRoute.ofDecl (h.routes.get i) := by
  simp [HostSpec.ofHost]

def HostRoute.patternDefined (read : ReadPattern) (r : HostRoute) : Prop :=
  match r.matcher with
  | .pattern text => (read text r.template).isSome
  | _ => True

theorem HostRoute.patternDefined_ofDecl {α : Type} (read : ReadPattern) (r : RouteDecl α) :
    HostRoute.patternDefined read (HostRoute.ofDecl r) ↔ PatternDefined read r := by
  cases r.matcher <;> rfl

def HostRoute.toMatcher (read : ReadPattern) (r : HostRoute)
    (ok : HostRoute.patternDefined read r) : Routing.Matcher :=
  match e : r.matcher with
  | .exact key => .exact key
  | .segment key => .prefixPath key
  | .pattern text =>
    have valid : (read text r.template).isSome := by
      simpa only [HostRoute.patternDefined, e] using ok
    let p := (read text r.template).get valid
    .pattern p.program p.groups

theorem HostRoute.toMatcher_ofDecl {α : Type} (read : ReadPattern) (r : RouteDecl α)
    (ok : PatternDefined read r) (ok' : HostRoute.patternDefined read (HostRoute.ofDecl r)) :
    HostRoute.toMatcher read (HostRoute.ofDecl r) ok' = Contract.matcher read r ok := by
  cases r with
  | mk m ex acc act rep =>
    cases m <;> rfl

theorem HostRoute.toMatcher_congr (read : ReadPattern) {r₁ r₂ : HostRoute} (eq : r₁ = r₂)
    (ok₁ : HostRoute.patternDefined read r₁) (ok₂ : HostRoute.patternDefined read r₂) :
    HostRoute.toMatcher read r₁ ok₁ = HostRoute.toMatcher read r₂ ok₂ := by
  subst eq
  rfl

def HostSpec.rules (spec : HostSpec) (read : ReadPattern)
    (ok : ∀ r ∈ spec.routes, HostRoute.patternDefined read r) :
    Routing.Rules spec.routes.length := fun i =>
  let r := spec.routes.get i
  ⟨HostRoute.toMatcher read r (ok r (spec.routes.get_mem i)), r.exclusions⟩

/-- Projecting a `Contract.Host` into `HostSpec` preserves the exact indexed
    `Routing.Rules` vector (original IDs, matchers, exclusions, templates). -/
theorem HostSpec.ofHost_rules {α : Type} (h : Host α) (read : ReadPattern)
    (ok : ∀ r ∈ h.routes, PatternDefined read r)
    (ok' : ∀ r ∈ (HostSpec.ofHost h).routes, HostRoute.patternDefined read r)
    (i : Fin h.routes.length) :
    (HostSpec.ofHost h).rules read ok' ⟨i.val, by simp [HostSpec.ofHost]⟩ =
      h.rules read ok i := by
  have hr : (HostSpec.ofHost h).routes.get ⟨i.val, by simp [HostSpec.ofHost]⟩ =
      HostRoute.ofDecl (h.routes.get i) := by
    simp [HostSpec.ofHost]
  have hok : HostRoute.patternDefined read (HostRoute.ofDecl (h.routes.get i)) := by
    rw [← hr]
    exact ok' _ ((HostSpec.ofHost h).routes.get_mem _)
  unfold HostSpec.rules Host.rules
  dsimp only
  congr 1
  · exact (HostRoute.toMatcher_congr read hr _ hok).trans
      (HostRoute.toMatcher_ofDecl read (h.routes.get i) (ok _ (h.routes.get_mem i)) hok)
  · exact congrArg HostRoute.exclusions hr

/-! ## 3. Routing Pipeline & Translation-Validated Optimizations (Steps 4–5) -/

/-- Abstract semantics of a selector machine (plain DFA, raw TDFA, reduced TDFA,
    or emitted native/table/mixed selector) for `n` original routes. -/
structure SelectorSemantics (n : Nat) (M : Type) where
  run : M → Path.Bytes → Option (Routing.Selection n)

/-- Semantic preservation relative to the independent routing specification on
    every canonical path. -/
def SelectorCorrect {n : Nat} {M : Type} (sem : SelectorSemantics n M)
    (rules : Routing.Rules n) (m : M) : Prop :=
  ∀ p, Path.Canonical p → sem.run m p = some (Routing.select rules p)

/-- An untrusted optimization pass paired with a verified Boolean validator.
    Neither optimizer heuristics nor budget limits enter the soundness proof. -/
structure CheckedPass {n : Nat} {M : Type} (sem : SelectorSemantics n M) where
  Cert : Type
  /-- May return `none` on budget exhaustion or inapplicability. -/
  propose : M → Option (M × Cert)
  /-- Independent finite validator. `false` covers both rejection and
      inconclusive outcomes. -/
  check : M → M → Cert → Bool
  sound : ∀ m m' c, check m m' c = true →
    ∀ p, Path.Canonical p → sem.run m' p = sem.run m p

/-- Optional pass: adopt the candidate only if proposed AND accepted by the
    verified checker; otherwise retain the previous verified machine. -/
def CheckedPass.applyOptional {n : Nat} {M : Type} {sem : SelectorSemantics n M}
    (pass : CheckedPass sem) (m : M) : M :=
  match pass.propose m with
  | none => m
  | some (m', cert) => if pass.check m m' cert then m' else m

/-- Required pass: fail closed (`none`) unless proposed AND explicitly accepted
    by the verified checker. Never treats an inconclusive result as success. -/
def CheckedPass.applyRequired {n : Nat} {M : Type} {sem : SelectorSemantics n M}
    (pass : CheckedPass sem) (m : M) : Option M :=
  match pass.propose m with
  | none => none
  | some (m', cert) => if pass.check m m' cert then some m' else none

theorem CheckedPass.optional_ok {n : Nat} {M : Type}
    {sem : SelectorSemantics n M} (pass : CheckedPass sem)
    {rules : Routing.Rules n} {m : M} (ok : SelectorCorrect sem rules m) :
    SelectorCorrect sem rules (pass.applyOptional m) := by
  intro p canon
  unfold applyOptional
  cases h : pass.propose m with
  | none => exact ok p canon
  | some pair =>
    obtain ⟨m', cert⟩ := pair
    by_cases acc : pass.check m m' cert = true
    · simp only [acc, ↓reduceIte]
      exact (pass.sound m m' cert acc p canon).trans (ok p canon)
    · simp only [acc]
      exact ok p canon

theorem CheckedPass.required_ok {n : Nat} {M : Type}
    {sem : SelectorSemantics n M} (pass : CheckedPass sem)
    {rules : Routing.Rules n} {m m' : M} (ok : SelectorCorrect sem rules m)
    (accepted : pass.applyRequired m = some m') :
    SelectorCorrect sem rules m' := by
  intro p canon
  unfold applyRequired at accepted
  cases h : pass.propose m with
  | none => simp [h] at accepted
  | some pair =>
    obtain ⟨cand, cert⟩ := pair
    simp only [h] at accepted
    by_cases acc : pass.check m cand cert = true
    · simp only [acc, ↓reduceIte, Option.some.injEq] at accepted
      subst accepted
      exact (pass.sound m cand cert acc p canon).trans (ok p canon)
    · simp [acc] at accepted

/-- A pipeline stage can be either optional (retains last verified machine on
    failure/budget exhaustion) or required (fails closed). -/
inductive Stage {n : Nat} {M : Type} (sem : SelectorSemantics n M) where
  | optional (pass : CheckedPass sem)
  | required (pass : CheckedPass sem)

def applyChain {n : Nat} {M : Type} {sem : SelectorSemantics n M} :
    List (Stage sem) → M → Option M
  | [], m => some m
  | .optional pass :: rest, m => applyChain rest (pass.applyOptional m)
  | .required pass :: rest, m => (pass.applyRequired m).bind (applyChain rest)

theorem applyChain_preserves {n : Nat} {M : Type} {sem : SelectorSemantics n M}
    (stages : List (Stage sem)) {rules : Routing.Rules n} {m m' : M}
    (ok : SelectorCorrect sem rules m) (done : applyChain stages m = some m') :
    SelectorCorrect sem rules m' := by
  induction stages generalizing m with
  | nil =>
    cases done
    exact ok
  | cons st rest ih =>
    cases st with
    | optional pass =>
      exact ih (pass.optional_ok ok) done
    | required pass =>
      simp only [applyChain, Option.bind_eq_some_iff] at done
      obtain ⟨mid, step, tail⟩ := done
      exact ih (pass.required_ok ok step) tail

/-- Swapping in any validated optimization chain preserves the full ordinary
    request decision (winning route, captures, guards, non-fallback denial, and
    effective policy) without modifying `Spec.Dispatch` or `Proof.Composition`. -/
theorem optimizer_reuses_dispatch {n m : Nat} {α M : Type}
    (sem : SelectorSemantics n M) (stages : List (Stage sem))
    (site : Site n m α) (ctx : Context n m)
    {base opt : M} (baseOK : SelectorCorrect sem site.rules base)
    (done : applyChain stages base = some opt)
    (raw p : Path.Bytes) (canon : Path.canon raw = some p) :
    (sem.run opt p).map (dispatch site ctx namedDecision) = some (decidePath site ctx raw) := by
  have optOK := applyChain_preserves stages baseOK done p (Path.canonical_of_success canon).1
  simp [optOK, decidePath, canon]

/-! ## 4. Merged Compiler Composition -/

/-- A merged build-host compiler (`gate-codegen`) exposes one policy boundary
    and one host routing boundary over paired `HostSpec` inputs, connected to
    an execution model for the compiled binary. -/
structure MergedCompiler (α Config Program : Type)
    (project : Config → Input α) (read : ReadPattern) (b : Build Config Program)
    (rust : Execution α Program) : Prop where
  policies : ∀ c f p (h : RustAccepted project b c f p),
    PredicateCorrect rust h.nix p
  hosts : ∀ c f p (h : RustAccepted project b c f p),
    ∃ ok : PatternsDefined read (project c),
      ∀ j : HostId (project c),
        let site := meaning h.nix ok j
        (∀ path, Path.Canonical path →
          rust.selector p j.val (routeCount (project c) j) path =
            some (Routing.select site.rules path)) ∧
        (∀ ctx raw,
          rust.request p j.val (routeCount (project c) j) (project c).policies.length ctx raw =
            some (decidePath site ctx raw))

/-- Composing the policy and routing boundaries discharges `CodegenCorrect`. -/
theorem merged_codegen_correct {α Config Program : Type}
    {project : Config → Input α} {read : ReadPattern}
    {b : Build Config Program} {rust : Execution α Program}
    (mc : MergedCompiler α Config Program project read b rust) :
    CodegenCorrect project read b rust := by
  intro c f p h
  obtain ⟨ok, hosts⟩ := mc.hosts c f p h
  exact ⟨ok, mc.policies c f p h, hosts⟩

/-- Adding the Nix frontend validity obligation discharges `Universal`. -/
theorem merged_universal {α Config Program : Type}
    {exports : Config → Prop} {project : Config → Input α} {read : ReadPattern}
    {b : Build Config Program} {rust : Execution α Program}
    (frontend : ∀ c, exports c → NixValid (project c))
    (mc : MergedCompiler α Config Program project read b rust) :
    Universal exports project read b rust :=
  combine frontend (merged_codegen_correct mc)

end GateStudy.Contract.Framework
