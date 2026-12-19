import Spec.Claims

/- The source language uses names. Binary nodes are the right fold of
   validated, nonempty Nix lists. An absent condition means login only. -/
namespace GateStudy.Spec.IAP
open GateStudy.Policy

inductive Named where
  | group (value : String)
  | claim (key value : String)
  | both (left right : Named)
  | either (left right : Named)

def branch (all : Bool) (x : Named) : List Named → Named
  | [] => x
  | y :: ys =>
    let rest := branch all y ys
    if all then .both x rest else .either x rest

def evalNamed (c : Client) (s : Session) : Named → Bool
  | .group v => c.group.any (fun k => (s.values k).contains v)
  | .claim k v => if k = "sub" then s.subject == v else (s.values k).contains v
  | .both x y => evalNamed c s x && evalNamed c s y
  | .either x y => evalNamed c s x || evalNamed c s y

theorem branch_correct (c : Client) (s : Session) (all : Bool) (x : Named) (xs : List Named) :
    evalNamed c s (branch all x xs) =
      if all then (x :: xs).all (evalNamed c s) else (x :: xs).any (evalNamed c s) := by
  induction xs generalizing x with
  | nil => cases all <;> simp [branch]
  | cons y ys ih => cases all <;> simp [branch, evalNamed, ih]

def member (c : Client) (key value : String) : Option Expr :=
  let i := c.schema.keys.idxOf key
  if i < c.schema.keys.length then some (.atom (.member i value)) else none

/-- Resolution checks both branches, including any that short circuit at runtime. -/
def resolve (c : Client) : Named → Option Expr
  | .group v => c.group.bind (fun key => member c key v)
  | .claim k v => if k = "sub" then some (.atom (.subject v)) else member c k v
  | .both x y => return .both (← resolve c x) (← resolve c y)
  | .either x y => return .either (← resolve c x) (← resolve c y)

private theorem member_ok {c : Client} {s : Session} (same : s.schema = c.schema)
    {k v : String} {p : Expr} (h : member c k v = some p) :
    eval s.slots p = (s.values k).contains v := by
  simp only [member] at h
  split at h <;> cases h
  simp only [Session.slots, same, eval]
  exact slot_agreement _ _ _ _ _ (by assumption)

theorem resolve_correct {c : Client} {s : Session} (same : s.schema = c.schema)
    {x : Named} {p : Expr} (ok : resolve c x = some p) :
    eval s.slots p = evalNamed c s x := by
  induction x generalizing p with
  | group v =>
    cases e : c.group <;> simp [resolve, e] at ok
    simp [evalNamed, e, member_ok same ok]
  | claim k v =>
    by_cases eq : k = "sub"
    · simp [resolve, eq] at ok
      cases ok
      simp [evalNamed, eq, eval, Policy.read, Session.slots, byName]
    · simp [resolve, eq] at ok
      simp [evalNamed, eq, member_ok same ok]
  | both x y ih jh | either x y ih jh =>
    cases hx : resolve c x <;> cases hy : resolve c y <;>
      simp [resolve, hx, hy] at ok
    cases ok
    simp [evalNamed, eval, ih hx, jh hy]

inductive Condition (α : Type) where
  | loginOnly
  | require (test : α)

def lower (c : Client) : Condition Named → Option (Condition Expr)
  | .loginOnly => some .loginOnly
  | .require x => (resolve c x).map .require

/-- Only a successfully linked site can supply a native policy. The proof
    fields prevent invalid references from being erased into login-only. -/
structure Binding where
  client : Client
  source : Condition Named
  resolved : Condition Expr
  schemaOK : client.valid
  linked : lower client source = some resolved

def bindPolicy (c : Client) (input : Condition Named) : Option Binding :=
  if valid : c.valid then
    match h : lower c input with
    | none => none
    | some p => some ⟨c, input, p, valid, h⟩
  else none

def allows (b : Binding) (s : Session) : Bool :=
  match b.source with
  | .loginOnly => true
  | .require x => evalNamed b.client s x

def runTape (b : Binding) (slots : Snapshot) : Option Bool :=
  match b.resolved with
  | .loginOnly => some true
  | .require p => indexed slots (compile p (.stop true) (.stop false)) 0 (leaves p)

def viaTape (b : Binding) (s : Session) := runTape b s.slots

theorem tape_agrees (b : Binding) (s : Session) (same : s.schema = b.client.schema) :
    viaTape b s = some (allows b s) := by
  have ok := b.linked
  unfold viaTape runTape allows
  cases hs : b.source <;> rw [hs] at ok
  · simp [lower] at ok
    rw [← ok]
  · rename_i x
    cases e : resolve b.client x <;> simp [lower, e] at ok
    simp only [← ok, indexed_compiler, resolve_correct same e]

/-- Join literal field lookup, ordered extraction, name resolution and
    the indexed compiler theorem for arbitrary verified documents. -/
theorem extracted_tape (b : Binding) (sub : String) (docs : Documents) (g : Grants) :
    runTape b (extractedSlots b.client.schema sub docs g) =
      some (allows b ⟨b.client.schema, sub, evidence b.client.schema docs g⟩) := by
  rw [extraction_agrees _ _ _ _ (unique_keys b.schemaOK)]
  exact tape_agrees b _ rfl

theorem positive_named (c : Client) (s t : Session) (sub : s.subject = t.subject)
    (inc : Subset s.values t.values) (p : Named) :
    evalNamed c s p = true → evalNamed c t p = true := by
  induction p with
  | group v =>
    cases h : c.group with
    | none => simp [evalNamed, h]
    | some k => simpa [evalNamed, h] using inc k v
  | claim k v =>
    by_cases h : k = "sub"
    · simp [evalNamed, h, sub]
    · simpa [evalNamed, h] using inc k v
  | both x y ih jh =>
    simp only [evalNamed, Bool.and_eq_true]
    exact fun ⟨a,b⟩ => ⟨ih a, jh b⟩
  | either x y ih jh =>
    simp only [evalNamed, Bool.or_eq_true]
    exact Or.imp ih jh

inductive Identity where
  | unavailable
  | anonymous
  | authenticated (session : Session)

inductive Decision where
  | unavailable
  | unauthenticated
  | denied
  | allowed
  deriving DecidableEq, Repr

def authorizeWith (predicate : Binding → Session → Bool) (b : Binding) : Identity → Decision
  | .unavailable => .unavailable
  | .anonymous => .unauthenticated
  | .authenticated s =>
    if s.schema = b.client.schema ∧ predicate b s then .allowed else .denied

def authorize := authorizeWith allows

theorem native_iff (b : Binding) (s : Session) :
    authorize b (.authenticated s) = .allowed ↔
    s.schema = b.client.schema ∧ allows b s := by
  simp [authorize, authorizeWith]

theorem wrong_client (b : Binding) (s : Session)
    (h : s.schema.registration ≠ b.client.schema.registration) :
    authorize b (.authenticated s) = .denied := by
  have neq : s.schema ≠ b.client.schema := fun eq => h (congrArg Schema.registration eq)
  simp [authorize, authorizeWith, neq]

theorem allows_mono (b : Binding) (s t : Session) (sub : s.subject = t.subject)
    (inc : Subset s.values t.values) : allows b s → allows b t := by
  unfold allows
  cases b.source with
  | loginOnly => exact id
  | require p => exact positive_named _ _ _ sub inc p

theorem denial_preserved (b : Binding) (s t : Session) (same : s.schema = t.schema)
    (sub : s.subject = t.subject) (inc : Subset s.values t.values)
    (denied : authorize b (.authenticated t) = .denied) :
    authorize b (.authenticated s) = .denied := by
  have stronger := allows_mono b s t sub inc
  simp [authorize, authorizeWith, same] at denied ⊢
  grind

theorem narrowing_preserves_denial (b : Binding) (sub : String) (docs : Documents)
    {g g' : Grants}
    (original : ∀ x, granted g'.original x = true → granted g.original x = true)
    (current : ∀ x, granted g'.current x = true → granted g.current x = true)
    (denied : authorize b (.authenticated
      ⟨b.client.schema, sub, evidence b.client.schema docs g⟩) = .denied) :
    authorize b (.authenticated
      ⟨b.client.schema, sub, evidence b.client.schema docs g'⟩) = .denied :=
  denial_preserved b _ ⟨b.client.schema, sub, evidence b.client.schema docs g⟩
    rfl rfl (narrower_grants _ _ original current) denied

theorem authorization_agrees (b : Binding) (identity : Identity) :
    authorizeWith (fun policy s => (viaTape policy s).getD false) b identity =
      authorize b identity := by
  cases identity with
  | anonymous | unavailable => rfl
  | authenticated s =>
    by_cases same : s.schema = b.client.schema
    · simp [authorizeWith, authorize, same, tape_agrees b s same]
    · simp [authorizeWith, authorize, same]

end GateStudy.Spec.IAP
