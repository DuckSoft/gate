import Contract.Link
import Contract.Rust
import Proof.Native
import Render

/- The source and target are intentionally separate. The model produces
   a policy match program and its Rust source. The production target is a
   program compiled from the three files produced in the same build.
   No reference site, policy table or graph is passed to the target. -/
namespace GateStudy.Contract
open GateStudy.Spec GateStudy.Spec.IAP

/-- Independent source meaning of regex text and its requested captures.
    A reference parser is an explicit parameter until parsing is verified.
    The regex argument and replacement are still strings at the boundary. -/
structure Pattern where
  program : Regex.Program
  groups : List Nat

abbrev ReadPattern := String → Option String → Option Pattern

variable {α : Type} {d : Input α} {read : ReadPattern}

/-- The independent source semantics must understand every accepted pattern,
    including unused rules. A gap in this interpretation is a proof obligation
    and cannot remove a build from RustAccepted. -/
def PatternDefined (read : ReadPattern) (r : RouteDecl α) : Prop :=
  match r.matcher with
  | .pattern text => (read text r.replacement).isSome
  | _ => True

def PatternsDefined (read : ReadPattern) (d : Input α) : Prop :=
  ∀ h ∈ d.hosts, ∀ r ∈ h.routes, PatternDefined read r

private def matcher (read : ReadPattern) (r : RouteDecl α) (ok : PatternDefined read r) :
    Routing.Matcher :=
  match e : r.matcher with
  | .exact key => .exact key
  | .segment key => .prefixPath key
  | .pattern text =>
    have valid : (read text r.replacement).isSome := by
      simpa only [PatternDefined, e] using ok
    let p := (read text r.replacement).get valid
    .pattern p.program p.groups

/-- The host compiler needs only this host and its local pattern
    interpretation. Policy and provider IDs are resolved separately. -/
def Host.rules (h : Host α) (read : ReadPattern)
    (ok : ∀ r ∈ h.routes, PatternDefined read r) : Routing.Rules h.routes.length := fun i =>
  let r := h.routes.get i
  ⟨matcher read r (ok r (h.routes.get_mem i)),r.exclusions⟩

abbrev HostId (d : Input α) := Fin d.hosts.length
abbrev routeCount (d : Input α) (j : HostId d) := (d.hosts.get j).routes.length

def meaning (wf : NixValid d) (ok : PatternsDefined read d) (j : HostId d) :
    Site (routeCount d j) d.policies.length α where
  policies := backend wf
  routes i :=
    let h := d.hosts.get j
    let r := h.routes.get i
    let mem := h.routes.get_mem i
    let valid := ok h (d.hosts.get_mem j) r mem
    let key := (wf.access h (d.hosts.get_mem j)).2 r mem
    ⟨⟨matcher read r valid, r.exclusions⟩, access d (effective h r) key, r.action⟩

theorem host_rules (wf : NixValid d) (ok : PatternsDefined read d) (j : HostId d) :
    (meaning wf ok j).rules = (d.hosts.get j).rules read (ok _ (d.hosts.get_mem j)) := rfl

/-- Total Lean policy model on Nix-valid inputs. No table, hand-written
    ID assignment or externally linked binding is an input to this function. -/
def generate (wf : NixValid d) := Native.arms (table wf) 0
def source (wf : NixValid d) := (Native.render (generate wf)).toUTF8

theorem generate_forward (wf : NixValid d) (i : Index d)
    (external : (d.policies.get i).kind = .forward)
    (client : Nat) (s : Policy.Snapshot) :
    Native.run i.val client s (generate wf) = false := by
  rw [generate, Native.dispatch_correct, forward_gap wf i external]
  rfl

/-- Every native policy in every well-formed input, every provider ID and
    every snapshot. The selector here uses the original field names. -/
theorem generate_oidc (wf : NixValid d) (i : Index d) {key : String} {x : Condition Allow}
    (h : (d.policies.get i).kind = .oidc key x) :
    ∃ c ∈ d.clients, c.schema.registration = key ∧
      ∀ client (s : Session), s.schema = c.schema →
        Native.run i.val client s.slots (generate wf) =
          (client == d.providers.idxOf key && match named x with
            | .loginOnly => true
            | .require p => evalNamed c s p) := by
  obtain ⟨row, atRow, id, registration, cond⟩ := native_binding wf i h
  have mem : row.binding.client ∈ d.clients := by
    rw [lookup_link] at atRow
    unfold link linkKind at atRow
    split at atRow
    · contradiction
    · cases atRow
      exact List.get_mem ..
  refine ⟨row.binding.client, mem, registration, ?_⟩
  intro client s same
  by_cases eq : client = row.provider
  · rw [eq, generate, Native.named_correct atRow s same, id]
    simp [allows, cond]
    cases named x <;> rfl
  · rw [generate, Native.dispatch_correct, atRow, ← id]
    simp [show (client == row.provider) = false from beq_eq_false_iff_ne.mpr eq]

/-- Policy code generation preserves the whole route decision for any
    source host. This theorem still uses the specification's route selector. -/
theorem generate_dispatch (wf : NixValid d) (ok : PatternsDefined read d) (j : HostId d)
    (ctx : Context (routeCount d j) d.policies.length) (raw p : Path.Bytes)
    (path : Path.canon raw = some p) :
    let site := meaning wf ok j
    dispatch site ctx (Native.decision (generate wf) (provider wf))
      (Routing.select site.rules p) = decidePath site ctx raw :=
  Native.dispatch_agrees _ _ _ _ (linked wf) raw p path

/-- The target sees only the resulting program and its request inputs.
    A trap or missing observation returns none. Denial and a route miss
    are ordinary results and are represented by some. -/
structure Execution (α Program : Type) where
  predicate : Program → Nat → Nat → Policy.Snapshot → Option Bool
  selector : Program → Nat → (n : Nat) → Path.Bytes → Option (Routing.Selection n)
  request : Program → Nat → (n m : Nat) → Context n m → Path.Bytes → Option (Outcome n α)

variable {Program : Type}

/-- The IAP obligation is independent of pattern parsing and routing. -/
def PredicateCorrect (rust : Execution α Program) (wf : NixValid d) (program : Program) : Prop :=
  ∀ id client s, rust.predicate program id client s = some (Native.run id client s (generate wf))

/-- The complete production obligation. Selectors must agree even for a
    route that would later be refused. Every host has the same policy table. -/
def Correct (rust : Execution α Program) (wf : NixValid d) (ok : PatternsDefined read d)
    (program : Program) : Prop :=
  PredicateCorrect rust wf program ∧
  ∀ j : HostId d, let site := meaning wf ok j
    (∀ p, Path.Canonical p →
      rust.selector program j.val (routeCount d j) p = some (Routing.select site.rules p)) ∧
    (∀ ctx raw, rust.request program j.val (routeCount d j) d.policies.length ctx raw =
      some (decidePath site ctx raw))

variable {Config : Type}

/-- Semantic preservation for every accepted build. Compilation may fail.
    Once it succeeds, the independent source meaning and every required
    program observation must be defined and agree. -/
def CodegenCorrect (project : Config → Input α) (read : ReadPattern)
    (b : Build Config Program) (rust : Execution α Program) : Prop :=
  ∀ config files program (accepted : RustAccepted project b config files program),
    ∃ ok : PatternsDefined read (project config), Correct rust accepted.nix ok program

/-- The public statement takes the actual Nix export and build result.
    Neither a successful reference parse nor a validation certificate
    is a premise. -/
def Universal (exports : Config → Prop) (project : Config → Input α) (read : ReadPattern)
    (b : Build Config Program) (rust : Execution α Program) : Prop :=
  ∀ config program, exports config → b.run config = .ok program →
    ∃ (wf : NixValid (project config)) (ok : PatternsDefined read (project config)),
      Correct rust wf ok program

variable {project : Config → Input α} {b : Build Config Program} {rust : Execution α Program}

/-- Equivalent formulation with the intermediate files hidden. -/
theorem codegen_iff :
    CodegenCorrect project read b rust ↔
      ∀ config (wf : NixValid (project config)) program, b.run config = .ok program →
        ∃ ok : PatternsDefined read (project config), Correct rust wf ok program := by
  constructor
  · intro compiler config wf program built
    obtain ⟨files, accepted⟩ := (accepted_iff project b config program).mpr ⟨wf, built⟩
    exact compiler config files program accepted
  · intro compiler config files program accepted
    exact compiler config accepted.nix program
      ((accepted_iff project b config program).mp ⟨files, accepted⟩).2

theorem combine {exports : Config → Prop}
    (frontend : ∀ config, exports config → NixValid (project config))
    (compiler : CodegenCorrect project read b rust) :
    Universal exports project read b rust := by
  intro config program exported built
  have wf := frontend config exported
  exact ⟨wf, codegen_iff.mp compiler config wf program built⟩

end GateStudy.Contract
