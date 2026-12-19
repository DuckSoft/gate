import Spec.IAP

/- The decision-bearing projection of merged Nix values. Attribute sets
   arrive in Nix iteration order. Pattern lists retain declaration order.
   No Rust indices, resolved slots, automata or proof of compilation occur
   in the input. The payload α identifies the original action. -/
namespace GateStudy.Contract
open GateStudy.Spec GateStudy.Spec.IAP

inductive Allow where
  | group (value : String)
  | claim (key value : String)
  | branch (all : Bool) (first : Allow) (rest : List Allow)

def Allow.named : Allow → Named
  | .group v => .group v
  | .claim k v => .claim k v
  | .branch op head rest => IAP.branch op head.named (rest.map Allow.named)

def Allow.nodes : Allow → Nat
  | .group _ | .claim .. => 1
  | .branch _ head rest => 1 + head.nodes + (rest.map Allow.nodes).sum

def Allow.depth : Allow → Nat
  | .group _ | .claim .. => 1
  | .branch _ head rest => 1 + (rest.map Allow.depth).foldl max head.depth

inductive PolicyKind where
  | forward
  | oidc (provider : String) (condition : Condition Allow)

structure PolicyDecl where
  name : String
  kind : PolicyKind

inductive Matcher where
  | exact (key : String)
  | segment (key : String)
  | pattern (regex : String)

structure RouteDecl (α : Type) where
  matcher : Matcher
  exclusions : List String
  access : Option String
  action : α
  -- The string used by build.rs for a proxy rewrite, file or redirect.
  replacement : Option String

structure Host (α : Type) where
  name : String
  defaultAccess : String
  routes : List (RouteDecl α)
  tablePrefixes : List String

structure Input (α : Type) where
  clients : List Client
  policies : List PolicyDecl
  hosts : List (Host α)

variable {α : Type}

def Input.providers (d : Input α) := d.clients.map (·.schema.registration)
def Input.names (d : Input α) := d.policies.map PolicyDecl.name
def effective (h : Host α) (r : RouteDecl α) := r.access.getD h.defaultAccess

def literal (x : String) : Prop :=
  x ≠ "" ∧ ∀ c ∈ x.toList, 32 ≤ c.toNat ∧ c.toNat ≠ 127

def scope (s : String) : Prop :=
  s ≠ "" ∧ ∀ c ∈ s.toList,
    33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c.toNat ≠ 34 ∧ c.toNat ≠ 92

/-- Nix checks the whole planned schema, including fields unused by allow.
    The registration is the provider's Nix name, not an OAuth client ID. -/
def clientNames (c : Client) : Prop :=
  c.schema.registration ≠ "" ∧
  (∀ ch ∈ c.schema.registration.toList, ch.isAlphanum ∨ ch = '-' ∨ ch = '_') ∧
  "openid" ∈ c.schema.requested ∧ (∀ s ∈ c.schema.requested, scope s) ∧
  ∀ k ∈ c.schema.keys, literal k

def hostName (s : String) : Prop :=
  let edge := fun ch : Char => ch.isLower || ch.isDigit
  s.toList.head?.any edge ∧ s.toList.getLast?.any edge ∧
    ∀ ch ∈ s.toList, edge ch ∨ ch = '.' ∨ ch = '-'

/-- Reference validity is membership in the client's own declarations.
    Both children must be valid even for short-circuiting operations. -/
def declared (c : Client) : Named → Prop
  | .group v => literal v ∧ ∃ k, c.group = some k ∧ k ∈ c.schema.keys
  | .claim k v => literal k ∧ literal v ∧ (k = "sub" ∨ k ∈ c.schema.keys)
  | .both a b | .either a b => declared c a ∧ declared c b

def allowed (c : Client) : Condition Allow → Prop
  | .loginOnly => True
  | .require x => x.depth ≤ 16 ∧ x.nodes ≤ 256 ∧ declared c x.named

def named : Condition Allow → Condition Named
  | .loginOnly => .loginOnly
  | .require x => .require x.named

def ValidPolicy (d : Input α) : PolicyKind → Prop
  | .forward => True
  | .oidc provider condition =>
    provider ∈ d.providers ∧
    ∀ c ∈ d.clients, c.schema.registration = provider → allowed c condition

def ValidAccess (d : Input α) (s : String) : Prop := s = "public" ∨ s ∈ d.names

def PolicyKind.identity : PolicyKind → Option String
  | .forward => none
  | .oidc name _ => some name

/-- Public routes impose no constraint. All effective nonpublic routes
    of a host use the same OIDC client or all use forward authentication. -/
def oneIdentity (d : Input α) (h : Host α) : Prop :=
  ∃ key, ∀ r ∈ h.routes, ∀ p ∈ d.policies,
    p.name = effective h r → p.kind.identity = key

def validPath (s : String) : Prop :=
  s.startsWith "/" ∧ ¬s.contains "?" ∧ ¬s.contains "%" ∧ ¬s.contains "//" ∧
  ¬s.contains "\\" ∧ ∀ part ∈ s.splitOn "/", part ∉ [".", "..", "_gate"]

def validPrefix (s : String) : Prop :=
  validPath s ∧ (s = "/" ∨ ¬s.endsWith "/") ∧ ¬s.contains "#" ∧
    ∀ c ∈ s.toList, 33 ≤ c.toNat ∧ c.toNat ≠ 127

def locationKey : Matcher → Option String
  | .exact k | .segment k => some k
  | .pattern _ => none

/-- Nix iterates the literal attribute set before the ordered pattern list.
    Read the order directly, without assuming that Rust has sorted by rank. -/
def layout (h : Host α) : Prop :=
  (h.routes.filterMap (fun r => locationKey r.matcher)).Nodup ∧
  (∀ k ∈ h.routes.filterMap (fun r => locationKey r.matcher), validPath k) ∧
  h.routes.Pairwise (fun a b => (locationKey a.matcher).isSome ∨ (locationKey b.matcher).isNone) ∧
  ∀ p ∈ h.tablePrefixes, validPrefix p

/-- Obligations of the Nix projection for the modeled fields. This is
    independent of all regex parsing, code generation and generated output. -/
structure NixValid (d : Input α) : Prop where
  hasHosts : d.hosts ≠ []
  hostNames : (d.hosts.map Host.name).Nodup
  hosts : ∀ h ∈ d.hosts, layout h
  bindings : ∀ h ∈ d.hosts, hostName h.name ∧ oneIdentity d h
  providers : d.providers.Nodup
  clients : ∀ c ∈ d.clients, c.valid
  schemaNames : ∀ c ∈ d.clients, clientNames c
  policies : d.names.Nodup
  reserved : "public" ∉ d.names
  backend : ∀ p ∈ d.policies, ValidPolicy d p.kind
  access : ∀ h ∈ d.hosts, ValidAccess d h.defaultAccess ∧
    ∀ r ∈ h.routes, ValidAccess d (effective h r)

end GateStudy.Contract
