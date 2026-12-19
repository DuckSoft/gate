import Native
import Proof.Composition

namespace GateStudy.Native
open GateStudy.Spec GateStudy.Spec.IAP

/-- Lift a match program on session slots through the ordinary identity
    and schema checks. The provider ID comes from the site binding. -/
def decision {m : Nat} (program : List Arm) (provider : Fin m → Nat) : NativeDecision m :=
  fun k => authorizeWith (fun _ s => run k.val (provider k) s.slots program)

theorem decision_correct {m : Nat} (provider : Fin m → Nat) {t : Table}
    (k : Fin m) (b : Binding) (h : lookup t k.val = some ⟨provider k, b⟩)
    (identity : Identity) :
    decision (arms t 0) provider k b identity = authorize b identity := by
  cases identity with
  | anonymous | unavailable => rfl
  | authenticated s =>
    by_cases same : s.schema = b.client.schema
    · have eq : run k.val (provider k) s.slots (arms t 0) = allows b s :=
        named_correct h s same
      simp [decision, authorize, authorizeWith, eq]
    · simp [decision, authorize, authorizeWith, same]

/-- Instantiate the policy premise of composition for every linked
    native table, without assuming the router implementation is correct. -/
theorem dispatch_agrees {n m : Nat} {α : Type} (site : Site n m α) (ctx : Context n m)
    (t : Table) (provider : Fin m → Nat)
    (linked : ∀ k b, site.policies k = .oidc b → lookup t k.val = some ⟨provider k, b⟩)
    (raw p : Path.Bytes) (path : Path.canon raw = some p) :
    dispatch site ctx (decision (arms t 0) provider) (Routing.select site.rules p) =
      decidePath site ctx raw :=
  compose site ctx (Routing.select site.rules) (decision (arms t 0) provider)
    (fun _ _ => rfl) (fun k b eq => decision_correct provider k b (linked k b eq))
    raw p path

end GateStudy.Native
