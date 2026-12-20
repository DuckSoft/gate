import Contract.Parse
import IAP.Marshal

open Aeneas Aeneas.Std generator
open GateStudy.Contract GateStudy.Spec GateStudy.Spec.IAP

namespace GateStudy.EmitterProof

variable {α Config Program : Type} {d : Input α}

/-- The single-pass production pipeline (resolve once → emit from resolved IR)
    on arbitrary typed Rust input. Only source declarations are related;
    termination, typed IR agreement, exact printed module, and decisions are
    all conclusions. -/
theorem policy_module (wf : NixValid d) {cs : Slice resolved.Client} {rs : Slice input.NativeV1}
    (abi : ABI d cs rs) :
    ∃ vec text,
      resolve.all writer cs rs = .ok (some vec) ∧
      vec.val.map decodeArm = generate wf ∧
      emitter.module writer "" (alloc.vec.Vec.deref vec) = .ok text ∧
      text.toUTF8 = Predicate.file (Predicate.code wf) ∧
      ∀ id client s, Predicate.run id client s (Predicate.code wf) =
        some (Native.run id client s (generate wf)) := by
  obtain ⟨vec, hres, hdec, hemit⟩ := module_correct wf abi
  exact ⟨vec, _, hres, hdec, hemit, (Predicate.generate_total wf).1.symm,
    fun id client s => Predicate.run_correct id client s (generate wf)⟩

/-- The other outputs and validation can fail independently. They do not
    provide the policy source, change the declarations or compute any
    policy decisions. -/
structure Environment (Config Program : Type) where
  other : Config → Except String (ByteArray × ByteArray)
  rustc : Files → Except String Program

def build (project : Config → Input α) (env : Environment Config Program) : Build Config Program where
  rustc := env.rustc
  codegen config :=
    match env.other config with
    | .error msg => .error msg
    | .ok (site, selectors) =>
      match Marshal.prepare (project config) with
      | none => .error "input exceeds Rust ABI"
      | some args =>
        match (resolve.all writer args.clients args.inputs).match with
        | .ok (some vec) =>
          match (emitter.module writer "" (alloc.vec.Vec.deref vec)).match with
          | .ok text => .ok ⟨site, selectors, text.toUTF8⟩
          | _ => .error "native emission failed"
        | _ => .error "policy resolution failed"

variable {project : Config → Input α} {env : Environment Config Program}
    {config : Config} {files : Files} {program : Program}

/-- Source-level preservation has no premise about rustc semantics.
    No per-site representation, source equality, certificate or successful
    execution of the reference compiler is required of the caller. -/
theorem accepted_source (accepted : RustAccepted project (build project env) config files program) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    ∀ id client s, Predicate.run id client s (Predicate.code accepted.nix) =
      some (Native.run id client s (generate accepted.nix)) := by
  have generated := accepted.generated
  cases other : env.other config with
  | error msg => simp [build, other] at generated
  | ok pair =>
    cases args : Marshal.prepare (project config) with
    | none => simp [build, other, args] at generated
    | some raw =>
      obtain ⟨vec, text, hres, _, hemit, printed, correct⟩ := policy_module accepted.nix raw.data
      simp [build, other, args, hres, hemit] at generated
      subst files
      exact ⟨printed, correct⟩

/-- Model the sequence of Claims calls using the emitted infix tokens.
    The specification consults the indexed policy table directly. -/
theorem accepted_calls (accepted : RustAccepted project (build project env) config files program) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    ∀ id client s, Predicate.calls id client s (Predicate.code accepted.nix) =
      Predicate.observed s client (Native.lookup (table accepted.nix) id) :=
  ⟨(accepted_source accepted).1, fun id client s =>
    Predicate.calls_correct id client s (table accepted.nix)⟩

/-- Specialize the source result to the original name-based policy,
    including the evidence extracted from the two documents and grants. -/
theorem named_claims (accepted : RustAccepted project (build project env) config files program)
    (i : Index (project config)) {key : String} {x : Condition Allow}
    (oidc : ((project config).policies.get i).kind = .oidc key x) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    ∃ c ∈ (project config).clients, c.schema.registration = key ∧
      ∀ client subject docs grants,
      let s : Session := ⟨c.schema, subject, evidence c.schema docs grants⟩
      Predicate.run i.val client (extractedSlots c.schema subject docs grants)
        (Predicate.code accepted.nix) =
        some (client == (project config).providers.idxOf key && match named x with
          | .loginOnly => true
          | .require p => evalNamed c s p) := by
  obtain ⟨c,mem,reg,h⟩ := Predicate.named_oidc accepted.nix i oidc
  refine ⟨(accepted_source accepted).1, c, mem, reg, ?_⟩
  intro client subject docs grants
  rw [extraction_agrees _ _ _ _ (unique_keys (accepted.nix.clients c mem))]
  exact h client _ rfl

/-- The source semantics receives only the actual bytes, IDs and snapshot.
    Parsing failure remains distinct from denial. -/
def evaluate (file : ByteArray) (id client : Nat) (s : Policy.Snapshot) :=
  (Parse.parse file).bind (Predicate.run id client s)

theorem accepted_bytes (accepted : RustAccepted project (build project env) config files program)
    (id client : Nat) (s : Policy.Snapshot) :
    evaluate files.policies id client s =
      some (Native.run id client s (generate accepted.nix)) := by
  obtain ⟨printed,correct⟩ := accepted_source accepted
  rw [evaluate,printed,Parse.roundtrip,Option.bind_some]
  exact correct id client s

/-- Fixed backend contract for well-formed programs in the emitted Rust
    subset. It is independent of Nix, name resolution and code generation.
    This is a premise about include!, the pure Claims reader and rustc. -/
def RustMatch (rustc : Files → Except String Program) (rust : Execution α Program) : Prop :=
  ∀ files program (arms : List Native.Arm), rustc files = .ok program →
    files.policies = Predicate.file (arms.map Predicate.emitCase) →
    ∀ id client s, rust.predicate program id client s =
      evaluate files.policies id client s

/-- First conjunct of Contract.Correct, for all accepted configurations.
    No hypothesis on regex, TDFA construction or the selected route. -/
theorem iap_correct (project : Config → Input α) (env : Environment Config Program)
    (rust : Execution α Program) (backend : RustMatch env.rustc rust) :
    ∀ config files program (accepted : RustAccepted project (build project env) config files program),
      PredicateCorrect rust accepted.nix program := by
  intro config files program accepted id client s
  exact (backend files program (generate accepted.nix) accepted.compiled
    (accepted_source accepted).1 id client s).trans (accepted_bytes accepted id client s)

/-- Connect the emitted policy program to ordinary request dispatch
    without assuming a working production route compiler. -/
theorem request (accepted : RustAccepted project (build project env) config files program)
    {read : ReadPattern} (ok : PatternsDefined read (project config))
    (j : HostId (project config))
    (ctx : Context (routeCount (project config) j) (project config).policies.length)
    (raw p : Path.Bytes) (path : Path.canon raw = some p) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    let site := meaning accepted.nix ok j
    let native : NativeDecision (project config).policies.length :=
      fun k => authorizeWith (fun _ s =>
        (Predicate.run k.val (provider accepted.nix k) s.slots
          (Predicate.code accepted.nix)).getD false)
    dispatch site ctx native (Routing.select site.rules p) = decidePath site ctx raw := by
  obtain ⟨printed, correct⟩ := accepted_source accepted
  refine ⟨printed, ?_⟩
  simp only [correct, Option.getD_some]
  exact generate_dispatch accepted.nix ok j ctx raw p path

end GateStudy.EmitterProof

#print axioms GateStudy.EmitterProof.literal_correct
#print axioms GateStudy.EmitterProof.find_client_correct
#print axioms GateStudy.EmitterProof.find_claim_correct
#print axioms GateStudy.EmitterProof.resolve_expr_correct
#print axioms GateStudy.EmitterProof.emit_expr_correct
#print axioms GateStudy.EmitterProof.resolve_all_correct
#print axioms GateStudy.EmitterProof.emit_module_correct
#print axioms GateStudy.EmitterProof.module_correct
#print axioms GateStudy.EmitterProof.policy_module
#print axioms GateStudy.EmitterProof.accepted_source
#print axioms GateStudy.EmitterProof.accepted_bytes
#print axioms GateStudy.EmitterProof.accepted_calls
#print axioms GateStudy.EmitterProof.named_claims
#print axioms GateStudy.EmitterProof.iap_correct
#print axioms GateStudy.EmitterProof.request
