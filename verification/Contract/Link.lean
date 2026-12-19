import Contract.Input
import Native
import Spec.Dispatch

namespace GateStudy.Contract
open GateStudy.Spec GateStudy.Spec.IAP

private theorem member_total {c : Client} {k : String} (v : String)
    (h : k ∈ c.schema.keys) : (member c k v).isSome := by
  simp [member, List.idxOf_lt_length_iff.mpr h]

/-- Every declared expression resolves, independently of the session. -/
theorem resolve_total {c : Client} {x : Named} (h : declared c x) :
    (resolve c x).isSome := by
  induction x with
  | group v =>
    obtain ⟨_, k, hk, mem⟩ := h
    simpa [resolve, hk] using member_total v mem
  | claim k v =>
    by_cases eq : k = "sub"
    · simp [resolve, eq]
    · simpa [resolve, eq] using member_total v (h.2.2.resolve_left eq)
  | both x y ix iy | either x y ix iy =>
    obtain ⟨a,b⟩ := h
    obtain ⟨_, hx⟩ := Option.isSome_iff_exists.mp (ix a)
    obtain ⟨_, hy⟩ := Option.isSome_iff_exists.mp (iy b)
    simp [resolve, hx, hy]

theorem lower_total {c : Client} {x : Condition Allow} (h : allowed c x) :
    (lower c (named x)).isSome := by
  cases x with
  | loginOnly => rfl
  | require a => simpa [lower, named] using resolve_total h.2.2

def binding (c : Client) (valid : c.valid) (x : Condition Allow) (ok : allowed c x) : Binding :=
  ⟨c, named x, (lower c (named x)).get (lower_total ok), valid,
    (Option.some_get (lower_total ok)).symm⟩

variable {α : Type} {d : Input α}

private def providerId (d : Input α) (key : String) (mem : key ∈ d.providers) :
    Fin d.clients.length :=
  ⟨d.providers.idxOf key, by
    have bound := List.idxOf_lt_length_iff.mpr mem
    simpa [Input.providers] using bound⟩

theorem provider_name (key : String) (mem : key ∈ d.providers) :
    (d.clients.get (providerId d key mem)).schema.registration = key := by
  have eq := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  simpa only [Input.providers, List.get_eq_getElem, providerId, List.getElem_map] using eq

def linkKind (wf : NixValid d) : (k : PolicyKind) → ValidPolicy d k → Option Native.Row
  | .forward, _ => none
  | .oidc key x, h =>
    let id := providerId d key h.1
    let c := d.clients.get id
    let mem := d.clients.get_mem id
    some ⟨id.val, binding c (wf.clients c mem) x (h.2 c mem (provider_name key h.1))⟩

abbrev Index (d : Input α) := Fin d.policies.length

def link (wf : NixValid d) (i : Index d) : Option Native.Row :=
  linkKind wf (d.policies.get i).kind (wf.backend _ (d.policies.get_mem i))

def table (wf : NixValid d) : Native.Table := List.ofFn (link wf)

def backend (wf : NixValid d) (i : Index d) : Backend :=
  match link wf i with
  | none => .forwardAuth
  | some row => .oidc row.binding

def provider (wf : NixValid d) (i : Index d) : Nat :=
  ((link wf i).map Native.Row.provider).getD 0

/-- Every slot has its original meaning, including gaps for forward auth. -/
theorem lookup_link (wf : NixValid d) (i : Index d) :
    Native.lookup (table wf) i.val = link wf i := by
  simp [table, Native.lookup, i.isLt]

theorem forward_gap (wf : NixValid d) (i : Index d)
    (h : (d.policies.get i).kind = .forward) :
    Native.lookup (table wf) i.val = none := by
  rw [lookup_link]
  have gap (k : PolicyKind) (ok : ValidPolicy d k) (eq : k = .forward) :
      linkKind wf k ok = none := by subst k; rfl
  exact gap _ (wf.backend _ (d.policies.get_mem i)) h

/-- The generated arm uses the named client and condition, even after gaps. -/
theorem native_binding (wf : NixValid d) (i : Index d) {key : String} {x : Condition Allow}
    (h : (d.policies.get i).kind = .oidc key x) :
    ∃ row, Native.lookup (table wf) i.val = some row ∧
      row.provider = d.providers.idxOf key ∧
      row.binding.client.schema.registration = key ∧ row.binding.source = named x := by
  rw [lookup_link]
  have atKey (k : PolicyKind) (ok : ValidPolicy d k) (eq : k = .oidc key x) :
      ∃ row, linkKind wf k ok = some row ∧ row.provider = d.providers.idxOf key ∧
        row.binding.client.schema.registration = key ∧ row.binding.source = named x := by
    subst k
    exact ⟨_, rfl, rfl, provider_name key ok.1, rfl⟩
  exact atKey _ (wf.backend _ (d.policies.get_mem i)) h

theorem linked (wf : NixValid d) (i : Index d) (b : Binding)
    (h : backend wf i = .oidc b) :
    Native.lookup (table wf) i.val = some ⟨provider wf i, b⟩ := by
  rw [lookup_link]
  unfold backend at h
  cases e : link wf i with
  | none => simp [e] at h
  | some r => simp [e] at h; simp [provider, e, ← h]

def access (d : Input α) (s : String) (ok : ValidAccess d s) : Access d.policies.length :=
  if pub : s = "public" then .unrestricted
  else .policy ⟨d.names.idxOf s, by
    have bound := List.idxOf_lt_length_iff.mpr (ok.resolve_left pub)
    simpa [Input.names] using bound⟩

theorem access_name (s : String) (ok : ValidAccess d s) :
    match access d s ok with
    | .unrestricted => s = "public"
    | .policy i => (d.policies.get i).name = s := by
  by_cases pub : s = "public"
  · simp [access, pub]
  · have eq := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (ok.resolve_left pub))
    simp only [access, dite_eq_right pub]
    simpa only [Input.names, List.get_eq_getElem, List.getElem_map] using eq

/-- Numbering inherited and overridden policy names preserves the single
    identity source of every host. Only public routes omit a policy ID. -/
theorem access_binding (wf : NixValid d) (h : Host α) (mem : h ∈ d.hosts) :
    ∃ key, ∀ r (atRoute : r ∈ h.routes),
      match access d (effective h r) ((wf.access h mem).2 r atRoute) with
      | .unrestricted => effective h r = "public"
      | .policy i => (d.policies.get i).name = effective h r ∧
          (d.policies.get i).kind.identity = key := by
  obtain ⟨key, unique⟩ := (wf.bindings h mem).2
  refine ⟨key, ?_⟩
  intro r atRoute
  have named := access_name (effective h r) ((wf.access h mem).2 r atRoute)
  cases e : access d (effective h r) ((wf.access h mem).2 r atRoute) with
  | unrestricted => rw [e] at named; exact named
  | policy i =>
    rw [e] at named
    exact ⟨named, unique r atRoute _ (d.policies.get_mem i) named⟩

end GateStudy.Contract
