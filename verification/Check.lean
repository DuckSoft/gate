import Lean.Data.Json
import Render

/- Read a named projection of the evaluated Nix options. Reconstruct
   both outputs without reading any generated Rust or precomputed IDs. -/
open Lean (Json toJson)
open GateStudy.Policy GateStudy.Native GateStudy.Spec.IAP

abbrev Check := Except String

def items (x : Json) : Check (List Json) := do
  return (← x.getArr?).toList

def literal (x : Json) : Check String := do
  let s ← x.getStr?
  if s.isEmpty || s.toList.any (fun c => c.toNat < 32 || c.toNat == 127) then
    throw "invalid literal"
  return s

def unique (xs : List String) : Check Unit := do
  unless xs.eraseDups.length == xs.length do throw "duplicate name"

def field (j : Json) : Check Claim := do
  let [key, source, kind, scopes] ← items j | throw "bad claim"
  let origin ← match source with
    | .str "idToken" => pure Source.idToken
    | .str "userInfo" => pure Source.userInfo
    | _ => throw "bad claim source"
  let ty ← match kind with
    | .str "string" => pure Kind.str
    | .str "stringList" => pure Kind.strs
    | _ => throw "bad claim type"
  return ⟨← literal key, origin, ty, ← (← items scopes).mapM literal⟩

def client (j : Json) : Check Client := do
  let [name, group, scopes, fields] ← items j | throw "bad client"
  let key ← if group == .null then pure none else some <$> literal group
  let schema : Schema := ⟨← literal name, ← (← items scopes).mapM literal,
    ← (← items fields).mapM field⟩
  let c : Client := ⟨schema, key⟩
  unless c.valid do throw s!"invalid schema for {schema.registration}"
  return c

-- Count the original source nodes before erasing singleton wrappers.
def expression (j : Json) : Nat → Check (Named × Nat)
  | 0 => throw "too deep"
  | d+1 => do
    match ← items j with
    | [.str "group", val] => return (.group (← literal val), 1)
    | [.str "claim", key, val] => return (.claim (← literal key) (← literal val), 1)
    | [.str op, children] =>
      unless op == "all" || op == "any" do throw "unknown operator"
      let xs ← (← items children).mapM (fun child => expression child d)
      let count := 1 + (xs.map Prod.snd).sum
      if count > 256 then throw "too many nodes"
      let head :: rest := xs.map Prod.fst | throw "empty operator"
      return (branch (op == "all") head rest, count)
    | _ => throw "invalid expression"

def condition (j : Json) : Check (Condition Named) := do
  match ← items j with
  | [.str "login"] => return .loginOnly
  | [.str "require", tree] => return .require (← expression tree 16).1
  | _ => throw "invalid condition"

def bindings (src : Json) : Check Table := do
  let [.str "gate-iap-source", version, clients, policies] ← items src | throw "bad source"
  unless version == toJson 2 do throw "unknown version"
  let providers ← (← items clients).mapM client
  let keys := providers.map (·.schema.registration)
  unique keys
  let mut names := []
  let mut rows := #[]
  for item in ← items policies do
    let [name, backend] ← items item | throw "bad binding"
    names := (← literal name) :: names
    match ← items backend with
    | [.str "forward"] => rows := rows.push none
    | [.str "oidc", provider, cond] =>
      let id := keys.idxOf (← literal provider)
      let some c := providers[id]? | throw "unknown provider"
      let some b := bindPolicy c (← condition cond) | throw "invalid claim reference"
      rows := rows.push (some (Row.mk id b))
    | _ => throw "unknown backend"
  unique names
  return rows.toList

def edge : Jump → Json
  | .stop b => .arr #["stop", toJson b]
  | .skip n => .arr #["skip", toJson n]

def instruction (i : Instruction) : Json :=
  let atom := match i.arg with
    | .subject v => Json.arr #["sub", toJson v]
    | .member n v => Json.arr #["member", toJson n, toJson v]
  .arr #[atom, edge i.yes, edge i.no]

def tape (a : Arm) : Json :=
  let condition := match a.test with
    | .loginOnly => Json.arr #["login"]
    | .require p =>
      let code := compile p (.stop true) (.stop false)
      Json.arr #["require", .arr (code.map instruction).toArray]
  .arr #[toJson a.id, toJson a.provider, condition]

def loadTable (src : String) : IO Table := do
  let source ← IO.ofExcept (Json.parse (← IO.FS.readFile src))
  IO.ofExcept (bindings source)

def main (args : List String) : IO Unit := do
  match args with
  | ["--emit", src, out] =>
    let t ← loadTable src
    IO.FS.writeBinFile out (render (arms t 0)).toUTF8
  | src :: file :: rest =>
    let t ← loadTable src
    unless accepts t (← IO.FS.readBinFile file) do throw (IO.userError "native mismatch")
    match rest with
    | [] => pure ()
    | [candidate] =>
      let want := Json.arr #["gate-iap-tape", toJson 1, .arr ((arms t 0).map tape).toArray]
      let actual ← IO.ofExcept (Json.parse (← IO.FS.readFile candidate))
      unless want == actual do throw (IO.userError "tape mismatch")
    | _ => throw (IO.userError "extra arguments")
    IO.println "accepted"
  | _ => throw (IO.userError "expected source, native module and optional comparison tape")
