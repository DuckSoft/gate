import Lean.Data.Json
import Contract.SiteText
import Contract.TransformText

/-!
# Live Differential Checker for `Contract.SiteText.read`

Reads real `nix/render.nix`-rendered `site.rs` files using the proved
`Contract.SiteText.read` parser and checks that:
1. `SiteText.read` succeeds on the full rendered `site.rs` bytes;
2. Every `PolicyId` in `ROUTE_POLICIES` and `ProviderId` in `POLICY_PROVIDERS`
   is in bounds;
3. When given an independent `verification/source.nix` JSON projection,
   `tables.providers` and `tables.policies` match 100% identically;
4. When additionally given an independent Nix host-route policy JSON array,
   `tables.hosts` matches 100% identically.
-/

open Lean (Json)
open GateStudy.Policy GateStudy.Spec.IAP GateStudy.Contract

abbrev Check := Except String

private def items (x : Json) : Check (List Json) := do
  return (← x.getArr?).toList

private def parseClaim (j : Json) : Check Claim := do
  let [key, source, kind, scopes] ← items j | throw "bad claim"
  let src ← match source with
    | .str "idToken" => pure Source.idToken
    | .str "userInfo" => pure Source.userInfo
    | _ => throw "bad claim source"
  let ty ← match kind with
    | .str "string" => pure Kind.str
    | .str "stringList" => pure Kind.strs
    | _ => throw "bad claim type"
  return ⟨← key.getStr?, src, ty, ← (← items scopes).mapM Json.getStr?⟩

private def parseSchema (j : Json) : Check Schema := do
  let [name, _group, scopes, fields] ← items j | throw "bad client"
  return ⟨← name.getStr?, ← (← items scopes).mapM Json.getStr?, ← (← items fields).mapM parseClaim⟩

private def parseSource (src : Json) : Check (List Schema × List (Option Nat)) := do
  let [.str "gate-iap-source", version, clients, policies] ← items src | throw "bad source"
  unless version == Lean.toJson 2 do throw "unknown version"
  let schemas ← (← items clients).mapM parseSchema
  let keys := schemas.map (·.registration)
  let pols ← (← items policies).mapM fun item => do
    let [_name, backend] ← items item | throw "bad binding"
    match ← items backend with
    | [.str "forward"] => return none
    | [.str "oidc", provider, _cond] =>
      let p ← provider.getStr?
      let idx := keys.idxOf p
      unless idx < schemas.length do throw s!"unknown provider {p}"
      return some idx
    | _ => throw "unknown backend"
  return (schemas, pols)

private def parseHosts (j : Json) : Check (List (List (Option Nat × Unit))) := do
  (← items j).mapM fun row => do
    (← items row).mapM fun cell => do
      if cell == .null then return (none, ())
      else return (some (← cell.getNat?), ())

private def checkBounds (t : Metadata.Tables Unit) : Check Unit := do
  for row in t.hosts do
    for (pol, _) in row do
      if let some k := pol then
        unless k < t.policies.length do throw s!"out-of-bounds PolicyId({k})"
  for pol in t.policies do
    if let some p := pol then
      unless p < t.providers.length do throw s!"out-of-bounds ProviderId({p})"

def main (args : List String) : IO Unit := do
  match args with
  | sitePath :: rest =>
    let bytes ← IO.FS.readBinFile sitePath
    let some tables := SiteText.read bytes
      | throw (IO.userError s!"SiteText.read failed on {sitePath}")
    let some rewrites := TransformText.read bytes
      | throw (IO.userError s!"TransformText.read failed on {sitePath}")
    IO.ofExcept (checkBounds tables)
    unless rewrites.length == tables.hosts.length do
      throw (IO.userError s!"ROUTE_REWRITES host count mismatch on {sitePath}")
    for (rwRow, polRow) in rewrites.zip tables.hosts do
      unless rwRow.length == polRow.length do
        throw (IO.userError s!"ROUTE_REWRITES route count mismatch on {sitePath}")
    match rest with
    | [] => pure ()
    | sourcePath :: more =>
      let srcJson ← IO.ofExcept (Json.parse (← IO.FS.readFile sourcePath))
      let (expProviders, expPolicies) ← IO.ofExcept (parseSource srcJson)
      unless tables.providers == expProviders do
        throw (IO.userError s!"PROVIDER_SCHEMAS mismatch on {sitePath}")
      unless tables.policies == expPolicies do
        throw (IO.userError s!"POLICY_PROVIDERS mismatch on {sitePath}")
      match more with
      | [] => pure ()
      | [hostsPath] =>
        let hostsJson ← IO.ofExcept (Json.parse (← IO.FS.readFile hostsPath))
        let expHosts ← IO.ofExcept (parseHosts hostsJson)
        unless tables.hosts == expHosts do
          throw (IO.userError s!"ROUTE_POLICIES mismatch on {sitePath}")
      | _ => throw (IO.userError "usage: SiteCheck <site.rs> [<source.json> [<hosts.json>]]")
    IO.println s!"accepted hosts={tables.hosts.length} policies={tables.policies.length} providers={tables.providers.length} rewrites={rewrites.length}"
  | [] => throw (IO.userError "usage: SiteCheck <site.rs> [<source.json> [<hosts.json>]]")
