import Lean.Data.Json
import Refinement

/- Reconstruct the comparison tape from the Nix fixture alone. Neither
   the emitted Rust code nor its slot table is input to this compiler. -/
open Lean (Json toJson)
open GateStudy.Policy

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

structure Client where
  name : String
  group : Option String
  fields : List String

def client (j : Json) : Check Client := do
  let [name, group, fields] ← items j | throw "bad client"
  let keys ← (← items fields).mapM literal
  unique keys
  if keys.contains "sub" then throw "reserved sub field"
  let key ← if group == .null then pure none else some <$> literal group
  if let some k := key then
    unless keys.contains k do throw "unknown group field"
  return ⟨← literal name, key, keys⟩

def member (c : Client) (k v : String) : Check Expr := do
  let i := c.fields.idxOf k
  unless i < c.fields.length do throw "unknown field"
  return .atom (.member i v)

-- Count the original source nodes before erasing singleton wrappers.
def resolve (c : Client) (j : Json) : Nat → Check (Expr × Nat)
  | 0 => throw "too deep"
  | d+1 => do
    match ← items j with
    | [.str "group", val] =>
      let some k := c.group | throw "shorthand disabled"
      return (← member c k (← literal val), 1)
    | [.str "claim", key, val] =>
      let k ← literal key
      let v ← literal val
      if k == "sub" then return (.atom (.subject v), 1)
      return (← member c k v, 1)
    | [.str op, children] =>
      unless op == "all" || op == "any" do throw "unknown operator"
      let xs ← (← items children).mapM (fun child => resolve c child d)
      let count := 1 + (xs.map Prod.snd).sum
      if count > 256 then throw "too many nodes"
      let head :: rest := xs.map Prod.fst | throw "empty operator"
      return (normalize (op == "all") head rest, count)
    | _ => throw "invalid expression"

def edge : Jump → Json
  | .stop b => .arr #["stop", toJson b]
  | .skip n => .arr #["skip", toJson n]

def instruction (i : Instruction) : Json :=
  let atom := match i.arg with
    | .subject v => Json.arr #["sub", toJson v]
    | .member n v => Json.arr #["member", toJson n, toJson v]
  .arr #[atom, edge i.yes, edge i.no]

def condition (c : Client) (j : Json) : Check Json := do
  match ← items j with
  | [.str "login"] => return .arr #["login"]
  | [.str "require", tree] =>
    let (p, _) ← resolve c tree 16
    let code := compile p (.stop true) (.stop false)
    return .arr #["require", .arr (code.map instruction).toArray]
  | _ => throw "invalid condition"

def expected (src : Json) : Check Json := do
  let [.str "gate-iap-source", version, clients, policies, inputs] ← items src
    | throw "bad source"
  unless version == toJson 1 do throw "unknown version"
  let providers ← (← items clients).mapM client
  unique (providers.map Client.name)
  let mut names := []
  let mut rows := #[]
  let mut remaining ← items inputs
  for (binding, id) in (← items policies).zipIdx do
    let [label, provider] ← items binding | throw "bad binding"
    names := (← literal label) :: names
    if provider == .null then continue
    let n ← provider.getNat?
    let some c := providers[n]? | throw "bad provider ID"
    let row :: rest := remaining | throw "missing row"
    remaining := rest
    let [idx, name, who, group, cond] ← items row | throw "bad policy"
    unless provider == toJson n && idx == toJson id && label == name &&
        who == toJson c.name && group == toJson c.group do throw "wrong binding"
    rows := rows.push (.arr #[idx, provider, ← condition c cond])
  unique names
  unless remaining.isEmpty do throw "extra row"
  return .arr #["gate-iap-tape", toJson 1, .arr rows]

def main (args : List String) : IO Unit := do
  let [src, candidate] := args | throw (IO.userError "expected source and candidate")
  let source ← IO.ofExcept (Json.parse (← IO.FS.readFile src))
  let want ← IO.ofExcept (expected source)
  let actual ← IO.ofExcept (Json.parse (← IO.FS.readFile candidate))
  unless want == actual do throw (IO.userError "tape mismatch")
  IO.println "accepted"
