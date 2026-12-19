import Spec.Dispatch

namespace GateStudy.Spec
open Path Routing IAP

variable {n m : Nat} {α : Type} (site : Site n m α) (ctx : Context n m)

private theorem dispatch_permit (choice : Selection n) (i : Fin n) (action : α) (xs : Spans) :
    dispatch site ctx namedDecision choice = .permit i action xs ↔
    choice = .hit i xs ∧ ctx.guards i ∧ checkAccess site ctx namedDecision i = .allowed ∧
      action = (site.routes i).action := by
  cases choice with
  | miss | invalid => simp [dispatch]
  | hit j js =>
    simp only [dispatch]
    split <;> simp_all <;> grind

/-- Source-level criteria for an ordinary request. No reference to the
    selector implementation or to a compiled policy appears on the RHS. -/
theorem permit_iff (raw : Bytes) (i : Fin n) (action : α) (xs : Spans) :
    decidePath site ctx raw = .permit i action xs ↔
    ∃ p, canon raw = some p ∧ Winner site.rules p i ∧
      captures p (site.rules i) = some xs ∧ ctx.guards i ∧
      checkAccess site ctx namedDecision i = .allowed ∧ action = (site.routes i).action := by
  unfold decidePath
  cases h : canon raw with
  | none => simp
  | some p =>
    simp [dispatch_permit, hit_iff, and_assoc]

/-- Failure belongs to the selected route. In particular it cannot turn
    into a permit for another route, regardless of lower-priority matches. -/
theorem no_fallback {raw p : Bytes} {i : Fin n} {xs : Spans}
    (path : canon raw = some p) (win : Winner site.rules p i)
    (proj : captures p (site.rules i) = some xs)
    (guard : ctx.guards i) (deny : checkAccess site ctx namedDecision i ≠ .allowed) :
    decidePath site ctx raw = .refused i (checkAccess site ctx namedDecision i) := by
  simp [decidePath, path, (hit_iff _ _ _ _).mpr ⟨win,proj⟩, dispatch, guard, deny]

/-- Hold all non-IAP checks fixed. A weaker context may lose a session
    entirely. A surviving session keeps its binding and subject. -/
structure Weaker (weak strong : Context n m) : Prop where
  guards : weak.guards = strong.guards
  external : weak.external = strong.external
  evidence : ∀ key s, weak.identity key = .authenticated s →
    ∃ t, strong.identity key = .authenticated t ∧ s.schema = t.schema ∧
      s.subject = t.subject ∧ Subset s.values t.values

private theorem access_mono {weak strong : Context n m} (h : Weaker weak strong) (i : Fin n)
    (ok : checkAccess site weak namedDecision i = .allowed) :
    checkAccess site strong namedDecision i = .allowed := by
  unfold checkAccess at ok ⊢
  cases a : (site.routes i).access with
  | unrestricted => rfl
  | policy k =>
    simp only [a] at ok
    dsimp only
    cases e : site.policies k with
    | forwardAuth => simpa [e, h.external] using ok
    | oidc b =>
      simp only [e, namedDecision] at ok ⊢
      cases who : weak.identity b.client.schema with
      | unavailable | anonymous => simp [who, authorize, authorizeWith] at ok
      | authenticated s =>
        obtain ⟨t,ht,same,sub,inc⟩ := h.evidence _ _ who
        rw [who, native_iff] at ok
        rw [ht, native_iff]
        exact ⟨same.symm.trans ok.1, allows_mono b s t sub inc ok.2⟩

/-- Losing normalized evidence cannot unlock a different action or alter
    capture spans. This statement does not order raw JSON documents. -/
theorem permit_mono {weak strong : Context n m} (h : Weaker weak strong)
    {raw : Bytes} {i : Fin n} {action : α} {xs : Spans}
    (ok : decidePath site weak raw = .permit i action xs) :
    decidePath site strong raw = .permit i action xs := by
  rw [permit_iff] at ok ⊢
  obtain ⟨p, path, win, spans, guard, access, bound⟩ := ok
  exact ⟨p, path, win, spans, h.guards ▸ guard, access_mono site h i access, bound⟩

def tapeDecision : NativeDecision m := fun _ =>
  authorizeWith (fun b s => (viaTape b s).getD false)

/-- Isolate the two future implementation obligations. Agreement on the
    selector must include the actual spans. Agreement on the native code
    must include client checks and login-only. Neither follows from parsing
    the output of an unrelated compiler. -/
theorem compose (router : Bytes → Selection n) (native : NativeDecision m)
    (routing : ∀ p, Canonical p → router p = select site.rules p)
    (iap : ∀ k b, site.policies k = .oidc b → ∀ s, native k b s = authorize b s)
    (raw p : Bytes) (path : canon raw = some p) :
    dispatch site ctx native (router p) = decidePath site ctx raw := by
  have eq : checkAccess site ctx native = checkAccess site ctx namedDecision := by
    funext i
    unfold checkAccess
    cases (site.routes i).access with
    | unrestricted => rfl
    | policy k =>
      dsimp only
      cases e : site.policies k with
      | forwardAuth => rfl
      | oidc b => exact iap k b e _
  rw [routing p (canonical_of_success path).1]
  simp only [decidePath, path]
  cases select site.rules p <;> simp [dispatch, eq]

/-- Instantiate the IAP side with the checked mathematical tape model. -/
theorem tape_dispatch (raw p : Bytes) (path : canon raw = some p) :
    dispatch site ctx tapeDecision (select site.rules p) = decidePath site ctx raw :=
  compose site ctx (select site.rules) tapeDecision (fun _ _ => rfl)
    (fun _ b _ => authorization_agrees b) raw p path

end GateStudy.Spec
