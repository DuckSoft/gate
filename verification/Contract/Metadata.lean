import Contract.Compiler

namespace GateStudy.Contract.Metadata
open Spec Spec.IAP

inductive Kind where
  | external
  | oidc (provider : Nat) (schema : Schema)

structure Bindings (n m : Nat) (α : Type) where
  routes : Fin n → Access m × α
  policies : Fin m → Kind

/-- Decision-bearing fields of the tables rendered in site.rs.
    Policy IDs include forward-authentication entries. Only native
    entries contain a provider ID. -/
structure Tables (α : Type) where
  hosts : List (List (Option Nat × α))
  policies : List (Option Nat)
  providers : List Schema

variable {α : Type} {d : Input α} {read : ReadPattern} {n m : Nat}

def providerSlot (d : Input α) : PolicyKind → Option Nat
  | .forward => none
  | .oidc name _ => some (d.providers.idxOf name)

def accessSlot (d : Input α) (key : String) :=
  if key = "public" then none else some (d.names.idxOf key)

def render (d : Input α) : Tables α where
  hosts := d.hosts.map fun h => h.routes.map fun r =>
    (accessSlot d (effective h r),r.action)
  policies := d.policies.map fun p => providerSlot d p.kind
  providers := d.clients.map (·.schema)

def route (m : Nat) (row : Option Nat × α) : Option (Access m × α) :=
  match row.1 with
  | none => some (.unrestricted,row.2)
  | some i => if h : i < m then some (.policy ⟨i,h⟩,row.2) else none

def policy (clients : List Schema) : Option Nat → Option Kind
  | none => some .external
  | some j => (clients[j]?).map (.oidc j)

def load (f : Fin n → Option α) : Option (Fin n → α) :=
  if ok : ∀ i, (f i).isSome then some fun i => (f i).get (ok i) else none

theorem load_eq {f : Fin n → Option α} {g : Fin n → α} (ok : ∀ i, f i = some (g i)) :
    load f = some g := by
  simp [load,ok]

def decode (t : Tables α) (j n m : Nat) : Option (Bindings n m α) := do
  let rows ← t.hosts[j]?
  if rows.length ≠ n ∨ t.policies.length ≠ m then none else
    let rs ← load (n := n) (fun i => rows[i.val]?.bind (route m))
    let ps ← load (n := m) (fun i => t.policies[i.val]?.bind (policy t.providers))
    return ⟨rs,ps⟩

def erase (site : Site n m α) (provider : Fin m → Nat) : Bindings n m α where
  routes i := ((site.routes i).access,(site.routes i).action)
  policies k := match site.policies k with
    | .forwardAuth => .external
    | .oidc b => .oidc (provider k) b.client.schema

private theorem backend_eq (wf : NixValid d) (k : PolicyKind) (h : ValidPolicy d k) :
    policy (render d).providers (providerSlot d k) =
    some (match linkKind wf k h with
      | none => Kind.external
      | some b => Kind.oidc b.provider b.binding.client.schema) := by
  cases k with
  | forward => rfl
  | oidc name x =>
    have bound : d.providers.idxOf name < d.clients.length := by
      simpa [Input.providers] using (List.idxOf_lt_length_iff.mpr h.1)
    simp [policy,providerSlot,render,bound,linkKind,binding]
    exact ⟨rfl,rfl⟩

theorem policies (wf : NixValid d) (ok : PatternsDefined read d) (j : HostId d)
    (k : Index d) :
    (render d).policies[k.val]?.bind (policy (render d).providers) =
      some ((erase (meaning wf ok j) (provider wf)).policies k) := by
  have eq := backend_eq wf (d.policies.get k).kind (wf.backend _ (d.policies.get_mem k))
  simp only [render,List.getElem?_map,List.getElem?_eq_getElem k.isLt,Option.map_some,
    Option.bind_some,erase,meaning,backend,provider,link]
  simp only [render,List.get_eq_getElem] at eq
  rw [eq]
  cases linkKind wf (d.policies.get k).kind (wf.backend _ (d.policies.get_mem k)) <;> rfl

private theorem access_eq (key : String) (ok : ValidAccess d key) (a : α) :
    route d.policies.length (accessSlot d key,a) = some (access d key ok,a) := by
  by_cases pub : key = "public"
  · simp [pub,accessSlot,route,access]
  · have bound := List.idxOf_lt_length_iff.mpr (ok.resolve_left pub)
    have lt : d.names.idxOf key < d.policies.length := by simpa [Input.names] using bound
    simp [accessSlot,route,access,pub,lt]

def rows (d : Input α) (j : HostId d) :=
  (d.hosts.get j).routes.map fun r => (accessSlot d (effective (d.hosts.get j) r),r.action)

theorem routes (wf : NixValid d) (ok : PatternsDefined read d) (j : HostId d)
    (i : Fin (routeCount d j)) :
    (rows d j)[i.val]?.bind (route d.policies.length) =
      some ((erase (meaning wf ok j) (provider wf)).routes i) := by
  have hi : i.val < (d.hosts.get j).routes.length := i.isLt
  rw [rows,List.getElem?_map,List.getElem?_eq_getElem hi]
  exact access_eq _ ((wf.access _ (d.hosts.get_mem j)).2 _ ((d.hosts.get j).routes.get_mem i)) _


theorem decode_render (wf : NixValid d) (ok : PatternsDefined read d) (j : HostId d) :
    decode (render d) j.val (routeCount d j) d.policies.length =
      some (erase (meaning wf ok j) (provider wf)) := by
  have found : (render d).hosts[j.val]? = some (rows d j) := by
    simp [render,rows,j.isLt]
  have len : (rows d j).length = routeCount d j := by simp [rows,routeCount]
  have count : (render d).policies.length = d.policies.length := by simp [render]
  unfold decode
  simp only [found,Option.bind_eq_bind,Option.bind_some,len,count,ne_eq,not_true_eq_false,
    or_self,↓reduceIte]
  rw [load_eq (routes wf ok j),load_eq (policies wf ok j)]
  rfl

end GateStudy.Contract.Metadata
