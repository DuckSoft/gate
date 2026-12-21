import Spec.Path
import Spec.Dispatch

/-!
# Upstream Request Transformation Specification (Issue #42)

Pure, deterministic specification of the third semantic core:
- Header ownership classification (`classifyHeader`)
- Credential & header-prefix validation
- RFC 3986 component percent-encoding and single-pass percent-decoding
- Three-mode ordered-field query transformation (`Preserve`, `Discard`, `Select`)
- Bounded target assembly (`maxTargetBytes = 16384`)
- Header removal, Origin replacement (no fabrication), and unique assignment

Independent of Pingora, Nix, systemd, and `http::Uri`.
-/

namespace GateStudy.Spec.Transform
open GateStudy.Spec GateStudy.Spec.Path

/-! ## 1. Byte Budgets -/

def maxCredentialBytes : Nat := 4096
def maxQueryNameBytes : Nat := 256
def maxTargetBytes : Nat := 16384

/-! ## 2. Header Ownership Classification -/

def asciiLower (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b

def eqLower (a b : Bytes) : Bool :=
  a.map asciiLower == b.map asciiLower

def isHeaderTokenByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 45

def isHeaderToken (name : Bytes) : Bool :=
  !name.isEmpty && name.all isHeaderTokenByte

inductive HeaderClass where
  | application
  | authOnly
  | removeOnly
  | reserved
  deriving DecidableEq, BEq, Repr

def reservedExact : List Bytes :=
  [ "host", "content-length", "transfer-encoding", "connection",
    "keep-alive", "upgrade", "te", "trailer", "expect",
    "forwarded", "x-real-ip", "x-user", "x-email", "origin" ].map Path.bytes

def reservedPrefixes : List Bytes :=
  [ "proxy-", "sec-websocket-", "x-forwarded-", "x-auth-request-", "x-gate-" ].map Path.bytes

def hasPrefix (pre xs : Bytes) : Bool :=
  xs.take pre.length == pre

def classifyHeader (name : Bytes) : HeaderClass :=
  if !isHeaderToken name then
    .reserved
  else
    let lo := name.map asciiLower
    if lo == Path.bytes "cookie" then .removeOnly
    else if lo == Path.bytes "authorization" then .authOnly
    else if reservedExact.contains lo || reservedPrefixes.any (fun p => hasPrefix p lo) then .reserved
    else .application

/-! ## 3. Credential & Header-Value Validation -/

def isOws (b : UInt8) : Bool :=
  b == 9 || b == 32

def isHeaderValueByte (b : UInt8) : Bool :=
  b == 9 || (32 ≤ b && b ≤ 126)

def isQueryCredByte (b : UInt8) : Bool :=
  32 ≤ b && b != 127

def stripTrailingNewline (raw : Bytes) : Bytes :=
  match raw.reverse with
  | 10 :: 13 :: rest => rest.reverse
  | 10 :: rest => rest.reverse
  | _ => raw

def validHeaderValue (v : Bytes) : Bool :=
  !v.isEmpty &&
  v.all isHeaderValueByte &&
  match v.head?, v.getLast? with
  | some h, some t => !isOws h && !isOws t
  | _, _ => false

def validHeaderPrefix (p : Bytes) : Bool :=
  p.all isHeaderValueByte &&
  match p.head? with
  | some h => !isOws h
  | none => true

def validateCredential (raw : Bytes) (forHeader : Bool) : Option Bytes :=
  let s := stripTrailingNewline raw
  if s.isEmpty || s.length > maxCredentialBytes then
    none
  else if forHeader then
    if validHeaderValue s then some s else none
  else
    if s.all isQueryCredByte then some s else none

/-! ## 4. Query Percent-Encoding & Single-Pass Decoding -/

def encodeComponent (val : Bytes) : Bytes :=
  val.flatMap fun b => if Path.unreserved b then [b] else Path.escape b

def decodeOne : Bytes → Option Bytes
  | [] => some []
  | b :: bs =>
    if b = 37 then
      match bs with
      | a :: c :: rest => do
        let v ← Path.decode a c
        return v :: (← decodeOne rest)
      | _ => none
    else do
      return b :: (← decodeOne bs)

/-! ## 5. Ordered-Field Query Contract -/

def validQueryName (k : Bytes) : Bool :=
  !k.isEmpty && k.length ≤ maxQueryNameBytes && k.all Path.unreserved

def splitAmp (q : Bytes) : List Bytes :=
  (q.splitOn 38).filter (fun s => !s.isEmpty)

def joinAmp : List Bytes → Bytes
  | [] => []
  | [x] => x
  | x :: y :: xs => x ++ [38] ++ joinAmp (y :: xs)

def fieldName (raw : Bytes) : Bytes :=
  raw.takeWhile (· != 61)

inductive Selection where
  | all
  | only (names : List Bytes)
  | except (names : List Bytes)
  deriving DecidableEq, Repr

def Selection.selects : Selection → Bytes → Bool
  | .all, _ => true
  | .only xs, k => xs.contains k
  | .except xs, k => !xs.contains k

def Selection.names : Selection → List Bytes
  | .all => []
  | .only xs => xs
  | .except xs => xs

inductive QueryPlan where
  | preserve
  | edit (selection : Selection) (set : List (Bytes × Bytes))
  deriving DecidableEq, Repr

def QueryPlan.wellFormed : QueryPlan → Prop
  | .preserve => True
  | .edit sel set =>
    (∀ kv ∈ set, validQueryName kv.1 = true) ∧
    (set.map Prod.fst).Nodup ∧
    (∀ k ∈ sel.names, validQueryName k = true) ∧
    sel.names.Nodup ∧
    (∀ k ∈ sel.names, k ∉ set.map Prod.fst)

def retainList (sel : Selection) (assigned : List Bytes) : List Bytes → Option (List Bytes)
  | [] => some []
  | raw :: rest => do
    let rn := fieldName raw
    if rn.isEmpty then none
    else
      let dk ← decodeOne rn
      let tail ← retainList sel assigned rest
      if sel.selects dk && !assigned.contains dk then
        some (raw :: tail)
      else
        some tail

def retainFields (sel : Selection) (assigned : List Bytes) (q : Bytes) : Option (List Bytes) :=
  retainList sel assigned (splitAmp q)

def encodeAssignment (kv : Bytes × Bytes) : Bytes :=
  kv.1 ++ [61] ++ encodeComponent kv.2

def encodeAssignments (set : List (Bytes × Bytes)) : List Bytes :=
  set.map encodeAssignment

def transformQuery (plan : QueryPlan) (input : Option Bytes) : Option (Option Bytes) :=
  match plan with
  | .preserve => some input
  | .edit (.only []) set =>
    let out := joinAmp (encodeAssignments set)
    some (if out.isEmpty then none else some out)
  | .edit sel set => do
    let kept ← retainFields sel (set.map Prod.fst) (input.getD [])
    let out := joinAmp (kept ++ encodeAssignments set)
    return if out.isEmpty then none else some out

def targetLen (pathLen retainedLen suffixLen : Nat) : Nat :=
  let hasQuery := retainedLen > 0 || suffixLen > 0
  let hasAmp := retainedLen > 0 && suffixLen > 0
  pathLen + (if hasQuery then 1 else 0) + retainedLen + (if hasAmp then 1 else 0) + suffixLen

def assembleTarget (path : Bytes) (query : Option Bytes) (checkCap : Bool) : Option Bytes :=
  let out := match query with
    | none => path
    | some q => path ++ [63] ++ q
  if checkCap && out.length > maxTargetBytes then none else some out

/-! ## 6. Header Transformation Contract -/

structure HeaderPlan where
  remove : List Bytes
  set : List (Bytes × Bytes)
  origin : Option Bytes
  deriving DecidableEq, Repr

def HeaderPlan.wellFormed (p : HeaderPlan) : Prop :=
  (∀ k ∈ p.remove, classifyHeader k ≠ .reserved) ∧
  (p.remove.map (List.map asciiLower)).Nodup ∧
  (∀ kv ∈ p.set, (classifyHeader kv.1 = .application ∨ classifyHeader kv.1 = .authOnly) ∧
    validHeaderValue kv.2 = true) ∧
  (p.set.map (fun kv => kv.1.map asciiLower)).Nodup ∧
  (∀ k ∈ p.remove, ∀ kv ∈ p.set, eqLower k kv.1 = false) ∧
  (∀ v, p.origin = some v → validHeaderValue v = true)

def applyHeaders (p : HeaderPlan) (sanitized : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  let dropped := sanitized.filter fun kv =>
    !(p.remove.any (eqLower kv.1) || p.set.any (fun a => eqLower kv.1 a.1))
  let withOrigin := match p.origin with
    | none => dropped
    | some ov => dropped.map fun kv =>
      if eqLower kv.1 (Path.bytes "origin") then (kv.1, ov) else kv
  withOrigin ++ p.set

/-! ## 7. Combined Proxy Transformation -/

structure RewritePlan where
  pathEdited : Bool
  query : QueryPlan
  headers : HeaderPlan
  deriving DecidableEq, Repr

def RewritePlan.isEdited (p : RewritePlan) : Bool :=
  p.pathEdited || match p.query with | .preserve => false | .edit .. => true

def transformProxy (plan : RewritePlan) (newPath : Bytes) (rawQuery : Option Bytes)
    (sanitized : List (Bytes × Bytes)) : Option (Bytes × List (Bytes × Bytes)) := do
  let q ← transformQuery plan.query rawQuery
  let target ← assembleTarget newPath q plan.isEdited
  return (target, applyHeaders plan.headers sanitized)

end GateStudy.Spec.Transform
