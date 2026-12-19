import Spec.Routing
import Spec.IAP

/- One bound virtual host, after the reserved endpoints and redirects.
   Access is already inherited from the host or explicitly overridden.
   The action is opaque, including its template plan. Only permission to
   invoke it is modeled, not expansion, I/O or the resulting HTTP status. -/
namespace GateStudy.Spec
open Path IAP

inductive Access (m : Nat) where
  | unrestricted
  | policy (id : Fin m)

inductive Backend where
  | forwardAuth
  | oidc (binding : Binding)

structure Route (m : Nat) (Action : Type) where
  rule : Routing.Rule
  access : Access m
  action : Action

structure Site (n m : Nat) (Action : Type) where
  routes : Fin n → Route m Action
  policies : Fin m → Backend

-- Guards and external outcomes may depend on the whole request. Their
-- evaluation is outside the selector and never influences route priority.
structure Context (n m : Nat) where
  guards : Fin n → Bool
  external : Fin m → Decision
  identity : Schema → Identity

inductive Outcome (n : Nat) (Action : Type) where
  | invalidPath
  | miss
  | invalidCaptures (id : Fin n)
  | blocked (id : Fin n)
  | refused (id : Fin n) (reason : Decision)
  | permit (id : Fin n) (action : Action) (spans : Spans)
  deriving DecidableEq, Repr

variable {n m : Nat} {α : Type} (site : Site n m α) (ctx : Context n m)

def Site.rules (s : Site n m α) : Routing.Rules n := fun i => (s.routes i).rule

abbrev NativeDecision (m : Nat) := Fin m → Binding → Identity → Decision

def namedDecision : NativeDecision m := fun _ => authorize

def checkAccess (native : NativeDecision m) (i : Fin n) : Decision :=
  match (site.routes i).access with
  | .unrestricted => .allowed
  | .policy k =>
    match site.policies k with
    | .forwardAuth => ctx.external k
    | .oidc b => native k b (ctx.identity b.client.schema)

/-- Both the access check and the action read the very same original row. -/
def dispatch (native : NativeDecision m) : Routing.Selection n → Outcome n α
  | .miss => .miss
  | .invalid i => .invalidCaptures i
  | .hit i xs =>
    if ctx.guards i then
      let d := checkAccess site ctx native i
      if d = .allowed then .permit i (site.routes i).action xs else .refused i d
    else .blocked i

/-- The input is the parsed path component. A query never enters canonicalization. -/
def decidePath (raw : Bytes) : Outcome n α :=
  match canon raw with
  | none => .invalidPath
  | some p => dispatch site ctx namedDecision (Routing.select site.rules p)

end GateStudy.Spec
