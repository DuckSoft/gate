import IAP.Dispatch

open Aeneas Aeneas.Std generator
open GateStudy.Spec.IAP GateStudy.Contract

/- Typed projection of nix/render.nix and nix/claims.nix. Produce the
   input slices themselves. The only failure here is a length or index
   which cannot be represented by the Rust ABI. In particular there is
   no policy validation or comparison with emitted code here. -/
namespace GateStudy.EmitterProof.Marshal

variable {X Y : Type} {R : Y → X → Prop}

private def slice (xs : List X) : Option {s : Slice X // s.val = xs} :=
  if h : xs.length ≤ Usize.max then some ⟨.from xs h, Slice.from_val xs h⟩ else none

private def str (s : String) : Option {t : Str // decode t = s} := do
  let bytes := s.toByteArray.toList.map (fun x => (⟨x.toBitVec⟩ : U8))
  let ⟨v,h⟩ ← slice bytes
  return ⟨v, decode_bytes s v h⟩

private def opt : (s : Option String) → Option {t : Option Str // t.map decode = s}
  | none => some ⟨none, rfl⟩
  | some s => do
    let ⟨v,h⟩ ← str s
    return ⟨some v, by simp [h]⟩

private abbrev One (R : Y → X → Prop) (x : X) := Option {y : Y // R y x}
private abbrev Many (R : Y → X → Prop) (xs : List X) :=
  Option {ys : List Y // List.Forall₂ R ys xs}

private def cons {x : X} {xs : List X} (hd : One R x) (tl : Many R xs) :
    Many R (x :: xs) := do
  let ⟨y,h⟩ ← hd
  let ⟨ys,t⟩ ← tl
  return ⟨y::ys, .cons h t⟩

private def items (f : (x : X) → One R x) : (xs : List X) → Many R xs
  | [] => some ⟨[], .nil⟩
  | x :: xs => cons (f x) (items f xs)

private def vector (f : (x : X) → One R x) (xs : List X) :
    Option {s : Slice Y // List.Forall₂ R s.val xs} := do
  let ⟨ys,h⟩ ← items f xs
  let ⟨s,e⟩ ← slice ys
  return ⟨s, e.symm ▸ h⟩

private def strings (xs : List String) : Option (Slice Str) := do
  let v ← vector (R := fun t s => decode t = s) str xs
  return v.val

private def field (f : Claim) : One (fun (t : input.Claim) (x : Claim) => decode t.name = x.key) f := do
  let ⟨k,h⟩ ← str f.key
  let needs ← strings f.needs
  let source := match f.source with
    | .idToken => input.ClaimSource.IdToken
    | .userInfo => input.ClaimSource.UserInfo
  let kind := match f.kind with
    | .str => input.ClaimType.String
    | .strs => input.ClaimType.StringList
  return ⟨⟨k,source,kind,needs⟩,h⟩

private theorem field_names {fs : List input.Claim} {fields : List Claim}
    (h : List.Forall₂ (fun t x => decode t.name = x.key) fs fields) :
    fs.map (decode ∘ input.Claim.name) = fields.map Claim.key := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [e, ih]

private def client (c : Client) : One ClientData c := do
  let ⟨n,hn⟩ ← str c.schema.registration
  let ⟨g,hg⟩ ← opt c.group
  let ⟨fs,hf⟩ ← vector (R := fun (t : input.Claim) (x : Claim) => decode t.name = x.key)
    field c.schema.fields
  let scopes ← strings c.schema.requested
  return ⟨⟨g,n,fs,scopes⟩, hn, hg, by
    change fs.val.map (decode ∘ input.Claim.name) = c.schema.fields.map Claim.key
    exact field_names hf⟩

private def branchData (op : Bool) (x : Allow) (xs : List Allow)
    (hd : One Encodes x) (tl : Many Encodes xs) : One Encodes (.branch op x xs) := do
  let ⟨ys,hy⟩ ← cons hd tl
  let ⟨cs,hc⟩ ← slice ys
  have pair : List.Forall₂ Encodes cs.val (x :: xs) := hc.symm ▸ hy
  return ⟨_, .branch op cs x xs pair.length_eq (fun _ h => pair.get _ h)⟩

mutual
  private def expr : (a : Allow) → One Encodes a
    | .group s => do
      let ⟨v,h⟩ ← str s
      return ⟨.Group v, h ▸ Encodes.group v⟩
    | .claim k s => do
      let ⟨key,e⟩ ← str k
      let ⟨v,h⟩ ← str s
      return ⟨.Claim key v, by rw [← e, ← h]; exact .claim key v⟩
    | .branch op x xs => branchData op x xs (expr x) (exprs xs)
  private def exprs : (xs : List Allow) → Many Encodes xs
    | [] => some ⟨[], .nil⟩
    | x :: xs => cons (expr x) (exprs xs)
end

private def condition : (x : Condition Allow) → One ConditionData x
  | .loginOnly => some ⟨.LoginOnly, .login⟩
  | .require a => do
    let ⟨e,h⟩ ← expr a
    return ⟨.Require e, .require h⟩

private def rows (clients : List Client) (i : Nat) :
    (ps : List PolicyDecl) → Option {rs : List input.NativeV1 // Rows i ps rs}
  | [] => some ⟨[], .nil⟩
  | ⟨n, .forward⟩ :: ps => do
    let ⟨rs,h⟩ ← rows clients (i+1) ps
    return ⟨rs, .forward n h⟩
  | ⟨n, .oidc key x⟩ :: ps => do
    if h : i < 2 ^ UScalarTy.Usize.numBits then
      let ⟨nm,hn⟩ ← str n
      let ⟨provider,hp⟩ ← str key
      let group := (clients.find? (fun c => c.schema.registration == key)).bind Client.group
      let ⟨g,_⟩ ← opt group
      let ⟨cond,hc⟩ ← condition x
      let ⟨rs,tail⟩ ← rows clients (i+1) ps
      let row : input.NativeV1 := ⟨Usize.ofNatCore i h, nm, provider, g, cond⟩
      have id : row.id.val = i := by simp [row]
      return ⟨row :: rs, by rw [← hn, ← hp]; exact .oidc row id hc tail⟩
    else none

structure Arguments {α : Type} (d : Input α) where
  clients : Slice resolved.Client
  inputs : Slice input.NativeV1
  data : ABI d clients inputs

def prepare {α : Type} (d : Input α) : Option (Arguments d) := do
  let ⟨cs,hc⟩ ← vector (R := ClientData) client d.clients
  let ⟨rs,hr⟩ ← rows d.clients 0 d.policies
  let ⟨inputs,e⟩ ← slice rs
  return ⟨cs, inputs, hc, e.symm ▸ hr⟩

end GateStudy.EmitterProof.Marshal
