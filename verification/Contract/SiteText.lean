import Contract.Metadata
import Contract.Literal

/-!
# Concrete `site.rs` UTF-8 Metadata Reader & Universal Round-Trip (Step 6a)

Reuses `Contract.Literal` (`number`, `quoted`, `decimal`, `literal`) directly —
no custom Rust AST or lexer — by reading the fixed-format, single-source-of-truth
decision-table header (`ROUTE_POLICIES`, `POLICY_PROVIDERS`, `PROVIDER_SCHEMAS`)
emitted by `nix/render.nix` and referenced directly by `SITE`.
-/

namespace GateStudy.Contract.SiteText
open GateStudy.Policy Spec Spec.IAP Contract.Literal

/-! ## 1. Reusable Combinators over `Contract.Literal.Reader` -/

def eat (pre : String) (xs : List Char) : Option (List Char) :=
  let ps := pre.toList
  if xs.take ps.length = ps then some (xs.drop ps.length) else none

theorem eat_ok (pre : String) (rest : List Char) :
    eat pre (pre.toList ++ rest) = some rest := by
  simp [eat]

private theorem eat_head_ne {pre : String} {a b : Char} {as bs : List Char}
    (hp : pre.toList = a :: as) (hne : a ≠ b) :
    eat pre (b :: bs) = none := by
  unfold eat
  rw [hp]
  simp [Ne.symm hne]

/-- Inline comma-space separated Rust slice body terminated by `]`. -/
def sepList {α : Type} (item : Reader α) : Nat → Reader (List α)
  | 0, _ => none
  | fuel + 1, xs =>
    if xs.head? = some ']' then some ([], xs.tail)
    else do
      let (a, tail) ← item xs
      match tail with
      | ',' :: ' ' :: more =>
        let (as, rest) ← sepList item fuel more
        return (a :: as, rest)
      | ']' :: rest => some ([a], rest)
      | _ => none

/-- Line-per-entry Rust slice body terminated by `];\n`. -/
def lines {α : Type} (item : Reader α) : Nat → Reader (List α)
  | 0, _ => none
  | fuel + 1, xs =>
    if xs.head? = some ']' then
      match eat "];\n" xs with
      | some rest => some ([], rest)
      | none => none
    else do
      let (a, ',' :: '\n' :: tail) ← item xs | none
      let (as, rest) ← lines item fuel tail
      return (a :: as, rest)

/-- Block body of a `const ... = &[...];` table: either empty (`];\n`, matching
    `rustfmt` and `nix/render.nix`) or newline-delimited lines (`\n...\n];\n`). -/
def block {α : Type} (item : Reader α) (fuel : Nat) : Reader (List α) := fun xs =>
  match eat "];\n" xs with
  | some rest => some ([], rest)
  | none =>
    match xs with
    | '\n' :: more => lines item fuel more
    | _ => none

def joinSep (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: y :: rest => x ++ sep ++ joinSep sep (y :: rest)

private theorem sepList_ok {α : Type} (item : Reader α) (fmt : α → String)
    (hitem : ∀ a rest, item ((fmt a).toList ++ rest) = some (a, rest))
    (hne : ∀ a, ∃ c cs, (fmt a).toList = c :: cs ∧ c ≠ ']')
    (xs : List α) (rest : List Char) (fuel : Nat) (hfuel : xs.length < fuel) :
    sepList item fuel ((joinSep ", " (xs.map fmt)).toList ++ ']' :: rest) = some (xs, rest) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ k => rfl
  | cons a as ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨c, cs, hfmt, hne_c⟩ := hne a
      cases as with
      | nil =>
        simp only [List.map_cons, List.map_nil, joinSep]
        have hhd : ((fmt a).toList ++ ']' :: rest).head? ≠ some ']' := by
          rw [hfmt]; simpa using hne_c
        rw [sepList, ite_eq_right hhd, hitem a (']' :: rest)]
        rfl
      | cons b bs =>
        simp only [List.map_cons, joinSep, String.toList_append, List.append_assoc]
        have hsp : ", ".toList = [',', ' '] := rfl
        rw [hsp]
        simp only [List.cons_append, List.nil_append]
        let tail := ',' :: ' ' :: ((joinSep ", " (fmt b :: bs.map fmt)).toList ++ ']' :: rest)
        have hhd : ((fmt a).toList ++ tail).head? ≠ some ']' := by
          rw [hfmt]; simpa using hne_c
        have hstep := hitem a tail
        have hrec := ih k (by simpa using hfuel)
        simp only [List.map_cons] at hrec
        rw [sepList, ite_eq_right hhd]
        change (do
          let (a', tail') ← item ((fmt a).toList ++ tail)
          match tail' with
          | ',' :: ' ' :: more =>
            let (as', rest') ← sepList item k more
            some (a' :: as', rest')
          | ']' :: rest' => some ([a'], rest')
          | _ => none) = _
        rw [hstep]
        simp only [Option.bind_eq_bind, Option.bind_some, tail, hrec]

private theorem lines_ok {α : Type} (item : Reader α) (fmt : α → String)
    (hitem : ∀ a rest, item ((fmt a).toList ++ rest) = some (a, rest))
    (hne : ∀ a, ∃ c cs, (fmt a).toList = c :: cs ∧ c ≠ ']')
    (xs : List α) (rest : List Char) (fuel : Nat) (hfuel : xs.length < fuel) :
    lines item fuel ((String.join (xs.map fun a => fmt a ++ ",\n")).toList ++ "];\n".toList ++ rest) =
      some (xs, rest) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ k =>
      have hempty : (String.join ([] : List String)).toList = [] := rfl
      simp only [List.map_nil, hempty, List.nil_append]
      rw [lines]
      have hhd : ("];\n".toList ++ rest).head? = some ']' := rfl
      rw [ite_eq_left hhd, eat_ok]
  | cons a as ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨c, cs, hfmt, hne_c⟩ := hne a
      have hjoin : String.join ((a :: as).map fun x => fmt x ++ ",\n") =
          fmt a ++ ",\n" ++ String.join (as.map fun x => fmt x ++ ",\n") :=
        String.join_append (l := [fmt a ++ ",\n"]) (m := as.map fun x => fmt x ++ ",\n")
      have hnl : ",\n".toList = [',', '\n'] := rfl
      simp only [hjoin, String.toList_append, List.append_assoc, hnl, List.cons_append, List.nil_append]
      let after := (String.join (as.map fun x => fmt x ++ ",\n")).toList ++ ("];\n".toList ++ rest)
      have hhd : ((fmt a).toList ++ ',' :: '\n' :: after).head? ≠ some ']' := by
        rw [hfmt]; simpa using hne_c
      have hstep := hitem a (',' :: '\n' :: after)
      have hrec := ih k (by simpa using hfuel)
      rw [lines, ite_eq_right hhd]
      change (do
        let (a', ',' :: '\n' :: tail') ← item ((fmt a).toList ++ ',' :: '\n' :: after) | none
        let (as', rest') ← lines item k tail'
        some (a' :: as', rest')) = _
      rw [hstep]
      simp only [Option.bind_eq_bind, Option.bind_some, after]
      rw [← List.append_assoc, hrec]
      rfl

private theorem block_ok {α : Type} (item : Reader α) (fmt : α → String)
    (hitem : ∀ a rest, item ((fmt a).toList ++ rest) = some (a, rest))
    (hne : ∀ a, ∃ c cs, (fmt a).toList = c :: cs ∧ c ≠ ']')
    (xs : List α) (rest : List Char) (fuel : Nat) (hfuel : xs.length < fuel) :
    block item fuel
      ((if xs.isEmpty then "];\n" else "\n" ++ String.join (xs.map fun a => fmt a ++ ",\n") ++ "];\n").toList ++ rest) =
      some (xs, rest) := by
  cases xs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, block, eat_ok]
  | cons a as =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, block, String.toList_append, List.append_assoc]
    have hnl : "\n".toList = ['\n'] := rfl
    rw [hnl, List.cons_append, List.nil_append]
    have hno : eat "];\n" ('\n' :: ((String.join ((a :: as).map fun x => fmt x ++ ",\n")).toList ++ ("];\n".toList ++ rest))) = none :=
      eat_head_ne (pre := "];\n") rfl (by decide)
    rw [hno, ← List.append_assoc]
    exact lines_ok item fmt hitem hne (a :: as) rest fuel hfuel

/-! ## 2. Fixed-Format Readers Matching `nix/render.nix` -/

def readRoutePolicy : Reader (Option Nat × Unit) := fun xs =>
  match eat "None" xs with
  | some rest => some ((none, ()), rest)
  | none => do
    let ys ← eat "Some(PolicyId(" xs
    let (k, ')' :: ')' :: rest) ← number 10 ys | none
    return ((some k, ()), rest)

def readHostRow : Reader (List (Option Nat × Unit)) := fun xs => do
  let ys ← eat "&[" xs
  sepList readRoutePolicy (ys.length + 1) ys

def readPolicyProvider : Reader (Option Nat) := fun xs =>
  match eat "None" xs with
  | some rest => some (none, rest)
  | none => do
    let ys ← eat "Some(ProviderId(" xs
    let (j, ')' :: ')' :: rest) ← number 10 ys | none
    return (some j, rest)

def readClaimSource : Reader Spec.IAP.Source := fun xs =>
  match eat "ClaimSource::IdToken" xs with
  | some rest => some (.idToken, rest)
  | none => (eat "ClaimSource::UserInfo" xs).map (.userInfo, ·)

def readClaimKind : Reader Policy.Kind := fun xs =>
  match eat "ClaimType::StringList" xs with
  | some rest => some (.strs, rest)
  | none => (eat "ClaimType::String" xs).map (.str, ·)

def readClaim : Reader Spec.IAP.Claim := fun xs => do
  let ys ← eat "Claim { name: " xs
  let (key, ys) ← quoted ys
  let ys ← eat ", source: " ys
  let (src, ys) ← readClaimSource ys
  let ys ← eat ", kind: " ys
  let (kind, ys) ← readClaimKind ys
  let ys ← eat ", requires: &[" ys
  let (needs, ys) ← sepList quoted (ys.length + 1) ys
  let rest ← eat " }" ys
  return (⟨key, src, kind, needs⟩, rest)

def readProvider : Reader Spec.IAP.Schema := fun xs => do
  let ys ← eat "ProviderSchema { name: " xs
  let (reg, ys) ← quoted ys
  let ys ← eat ", scopes: &[" ys
  let (scopes, ys) ← sepList quoted (ys.length + 1) ys
  let ys ← eat ", claims: &[" ys
  let (fields, ys) ← sepList readClaim (ys.length + 1) ys
  let rest ← eat " }" ys
  return (⟨reg, scopes, fields⟩, rest)

def fileHeader : String :=
  "use crate::model::*;\n" ++
  "#[allow(unused_imports)]\n" ++
  "use crate::policy_input::{Condition, Expr, NativeV1};\n" ++
  "#[allow(dead_code)]\n" ++
  "const ROUTE_POLICIES: &[&[Option<PolicyId>]] = &["

def policyHeader : String :=
  "#[allow(dead_code)]\n" ++
  "const POLICY_PROVIDERS: &[Option<ProviderId>] = &["

def providerHeader : String :=
  "#[allow(dead_code)]\n" ++
  "const PROVIDER_SCHEMAS: &[ProviderSchema] = &["

/-- Concrete UTF-8 `SiteReader Unit` reading the single-source-of-truth
    decision tables at the top of `site.rs`. Non-decision plumbing after
    `PROVIDER_SCHEMAS` is ignored without parsing. -/
def read (file : ByteArray) : Option (Metadata.Tables Unit) := do
  let s ← String.fromUTF8? file
  let fuel := s.length + 1
  let xs ← eat fileHeader s.toList
  let (hosts, ys) ← block readHostRow fuel xs
  let ys ← eat policyHeader ys
  let (policies, zs) ← block readPolicyProvider fuel ys
  let zs ← eat providerHeader zs
  let (providers, _) ← block readProvider fuel zs
  return ⟨hosts, policies, providers⟩

/-! ## 3. Canonical Header Printer & Universal Round-Trip Theorems -/

def fmtRoutePolicy : Option Nat × Unit → String
  | (none, ()) => "None"
  | (some k, ()) => "Some(PolicyId(" ++ toString k ++ "))"

def fmtHostRow (rows : List (Option Nat × Unit)) : String :=
  "&[" ++ joinSep ", " (rows.map fmtRoutePolicy) ++ "]"

def fmtPolicyProvider : Option Nat → String
  | none => "None"
  | some j => "Some(ProviderId(" ++ toString j ++ "))"

def fmtClaimSource : Spec.IAP.Source → String
  | .idToken => "ClaimSource::IdToken"
  | .userInfo => "ClaimSource::UserInfo"

def fmtClaimKind : Policy.Kind → String
  | .str => "ClaimType::String"
  | .strs => "ClaimType::StringList"

def fmtClaim (c : Spec.IAP.Claim) : String :=
  "Claim { name: " ++ Native.quote c.key ++
  ", source: " ++ fmtClaimSource c.source ++
  ", kind: " ++ fmtClaimKind c.kind ++
  ", requires: &[" ++ joinSep ", " (c.needs.map Native.quote) ++ "] }"

def fmtProvider (s : Spec.IAP.Schema) : String :=
  "ProviderSchema { name: " ++ Native.quote s.registration ++
  ", scopes: &[" ++ joinSep ", " (s.requested.map Native.quote) ++
  "], claims: &[" ++ joinSep ", " (s.fields.map fmtClaim) ++ "] }"

def fmtBlock {α : Type} (fmt : α → String) (xs : List α) : String :=
  if xs.isEmpty then "];\n"
  else "\n" ++ String.join (xs.map fun a => fmt a ++ ",\n") ++ "];\n"

def renderTables (t : Metadata.Tables Unit) : String :=
  fileHeader ++ fmtBlock fmtHostRow t.hosts ++
  policyHeader ++ fmtBlock fmtPolicyProvider t.policies ++
  providerHeader ++ fmtBlock fmtProvider t.providers

def renderHeader (d : Input Unit) : String :=
  renderTables (Metadata.render d)

private theorem joinSep_len_ge {α : Type} (f : α → String) (hpos : ∀ a, 0 < (f a).length)
    (xs : List α) : xs.length ≤ (joinSep ", " (xs.map f)).length := by
  induction xs with
  | nil => simp [joinSep]
  | cons a as ih =>
    cases as with
    | nil =>
      have := hpos a
      simp [joinSep]; omega
    | cons b bs =>
      have ha := hpos a
      simp only [List.map_cons, List.length_cons, joinSep, String.length_append] at ih ⊢
      have hsep : (", ").length = 2 := rfl
      omega

private theorem join_lines_len_ge {α : Type} (f : α → String) (xs : List α) :
    xs.length ≤ (String.join (xs.map fun a => f a ++ ",\n")).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have hjoin : String.join ((a :: as).map fun x => f x ++ ",\n") =
        f a ++ ",\n" ++ String.join (as.map fun x => f x ++ ",\n") :=
      String.join_append (l := [f a ++ ",\n"]) (m := as.map fun x => f x ++ ",\n")
    rw [hjoin, String.length_append, String.length_append, List.length_cons]
    have hnl : (",\n").length = 2 := rfl
    omega

private theorem fmtBlock_len_ge {α : Type} (f : α → String) (xs : List α) :
    xs.length ≤ (fmtBlock f xs).length := by
  cases xs with
  | nil => simp [fmtBlock]
  | cons a as =>
    have := join_lines_len_ge f (a :: as)
    simp only [fmtBlock, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, String.length_append]
    omega

private theorem quote_head (s : String) :
    ∃ cs, (Native.quote s).toList = '"' :: cs := by
  have hlit := Contract.Literal.literal s []
  cases h : (Native.quote s).toList with
  | nil => rw [h] at hlit; simp [quoted] at hlit
  | cons c cs =>
    rw [h] at hlit
    cases hc : c == '"' with
    | true =>
      have : c = '"' := by simpa using hc
      subst this
      exact ⟨cs, rfl⟩
    | false =>
      have hne : c ≠ '"' := by intro e; subst e; simp at hc
      unfold quoted at hlit
      cases c with
      | mk val valid =>
        split at hlit
        · rename_i xs heq; cases heq; exact absurd rfl hne
        · simp at hlit

private theorem quote_ne_rbracket (s : String) :
    ∃ c cs, (Native.quote s).toList = c :: cs ∧ c ≠ ']' := by
  obtain ⟨cs, h⟩ := quote_head s
  exact ⟨'"', cs, h, by decide⟩

private theorem quote_pos (s : String) : 0 < (Native.quote s).length := by
  obtain ⟨cs, h⟩ := quote_head s
  have := congrArg List.length h
  rw [String.length_toList] at this
  simp at this
  omega

private theorem routePolicy_ok (p : Option Nat × Unit) (rest : List Char) :
    readRoutePolicy ((fmtRoutePolicy p).toList ++ rest) = some (p, rest) := by
  rcases p with ⟨pol, ⟨⟩⟩
  cases pol with
  | none => rw [fmtRoutePolicy, readRoutePolicy, eat_ok]
  | some k =>
    have hpre : ("Some(PolicyId(" ++ toString k ++ "))").toList ++ rest =
        'S' :: ("ome(PolicyId(".toList ++ ((toString k).toList ++ ("))".toList ++ rest))) := by
      simp only [String.toList_append, List.append_assoc]
      rfl
    have hnone : eat "None" (("Some(PolicyId(" ++ toString k ++ "))").toList ++ rest) = none := by
      rw [hpre]; exact eat_head_ne (pre := "None") rfl (by decide)
    have hdec := decimal k ')' (')' :: rest) (by decide)
    have hclose : "))".toList = [')', ')'] := rfl
    rw [fmtRoutePolicy, readRoutePolicy, hnone]
    simp only [String.toList_append, List.append_assoc, eat_ok, Option.bind_eq_bind, Option.bind_some,
      hclose, List.cons_append, List.nil_append]
    rw [hdec]
    rfl

private theorem hostRow_ok (rows : List (Option Nat × Unit)) (rest : List Char) :
    readHostRow ((fmtHostRow rows).toList ++ rest) = some (rows, rest) := by
  have hpos : ∀ p, 0 < (fmtRoutePolicy p).length := by
    intro ⟨pol, ⟨⟩⟩
    cases pol with
    | none => decide
    | some k =>
      simp only [fmtRoutePolicy, String.length_append]
      have h : ("Some(PolicyId(").length = 14 := rfl
      omega
  have hne : ∀ p, ∃ c cs, (fmtRoutePolicy p).toList = c :: cs ∧ c ≠ ']' := by
    intro ⟨pol, ⟨⟩⟩
    cases pol with
    | none => exact ⟨'N', "one".toList, rfl, by decide⟩
    | some k =>
      exact ⟨'S', "ome(PolicyId(".toList ++ (toString k).toList ++ "))".toList,
        by simp only [fmtRoutePolicy, String.toList_append, List.append_assoc]; rfl, by decide⟩
  have hroom : rows.length < ((joinSep ", " (rows.map fmtRoutePolicy)).toList ++ ']' :: rest).length + 1 := by
    have := joinSep_len_ge fmtRoutePolicy hpos rows
    rw [← String.length_toList] at this
    simp; omega
  have hrb : "]".toList = [']'] := rfl
  simp only [fmtHostRow, readHostRow, String.toList_append, List.append_assoc, eat_ok,
    Option.bind_eq_bind, Option.bind_some, hrb, List.cons_append, List.nil_append]
  exact sepList_ok readRoutePolicy fmtRoutePolicy routePolicy_ok hne rows rest _ hroom

private theorem policyProvider_ok (p : Option Nat) (rest : List Char) :
    readPolicyProvider ((fmtPolicyProvider p).toList ++ rest) = some (p, rest) := by
  cases p with
  | none => rw [fmtPolicyProvider, readPolicyProvider, eat_ok]
  | some j =>
    have hpre : ("Some(ProviderId(" ++ toString j ++ "))").toList ++ rest =
        'S' :: ("ome(ProviderId(".toList ++ ((toString j).toList ++ ("))".toList ++ rest))) := by
      simp only [String.toList_append, List.append_assoc]
      rfl
    have hnone : eat "None" (("Some(ProviderId(" ++ toString j ++ "))").toList ++ rest) = none := by
      rw [hpre]; exact eat_head_ne (pre := "None") rfl (by decide)
    have hdec := decimal j ')' (')' :: rest) (by decide)
    have hclose : "))".toList = [')', ')'] := rfl
    rw [fmtPolicyProvider, readPolicyProvider, hnone]
    simp only [String.toList_append, List.append_assoc, eat_ok, Option.bind_eq_bind,
      Option.bind_some, hclose, List.cons_append, List.nil_append]
    rw [hdec]
    rfl

private theorem claimSource_ok (s : Spec.IAP.Source) (rest : List Char) :
    readClaimSource ((fmtClaimSource s).toList ++ rest) = some (s, rest) := by
  cases s with
  | idToken => rw [fmtClaimSource, readClaimSource, eat_ok]
  | userInfo =>
    have hno : eat "ClaimSource::IdToken" ("ClaimSource::UserInfo".toList ++ rest) = none := by
      unfold eat
      have h : ("ClaimSource::UserInfo".toList ++ rest).take "ClaimSource::IdToken".toList.length ≠
          "ClaimSource::IdToken".toList := by
        intro eq
        have h13 := congrArg (fun l => l[13]?) eq
        simp at h13
      exact ite_eq_right h
    rw [fmtClaimSource, readClaimSource, hno, eat_ok]
    rfl

private theorem claim_ok (c : Spec.IAP.Claim) (rest : List Char) :
    readClaim ((fmtClaim c).toList ++ rest) = some (c, rest) := by
  cases c with
  | mk key src kind needs =>
    let afterKind := ", requires: &[".toList ++ ((joinSep ", " (needs.map Native.quote)).toList ++ ("] }".toList ++ rest))
    have hkind : readClaimKind ((fmtClaimKind kind).toList ++ afterKind) = some (kind, afterKind) := by
      cases kind with
      | strs => rw [fmtClaimKind, readClaimKind, eat_ok]
      | str =>
        have hno : eat "ClaimType::StringList" ("ClaimType::String".toList ++ afterKind) = none := by
          unfold eat
          have h : ("ClaimType::String".toList ++ afterKind).take "ClaimType::StringList".toList.length ≠
              "ClaimType::StringList".toList := by
            intro eq
            have h17 := congrArg (fun l => l[17]?) eq
            simp [afterKind] at h17
          exact ite_eq_right h
        rw [fmtClaimKind, readClaimKind, hno, eat_ok]
        rfl
    have hreqs_room : needs.length < ((joinSep ", " (needs.map Native.quote)).toList ++ ']' :: ' ' :: '}' :: rest).length + 1 := by
      have := joinSep_len_ge Native.quote quote_pos needs
      rw [← String.length_toList] at this
      simp; omega
    have hreqs := sepList_ok quoted Native.quote Contract.Literal.literal quote_ne_rbracket needs (' ' :: '}' :: rest) _ hreqs_room
    have hclose : "] }".toList = [']', ' ', '}'] := rfl
    simp only [fmtClaim, readClaim, String.toList_append, List.append_assoc, eat_ok,
      Option.bind_eq_bind, Option.bind_some, Contract.Literal.literal, claimSource_ok]
    rw [hkind]
    simp only [afterKind, Option.bind_some, eat_ok, hclose, List.cons_append, List.nil_append]
    rw [hreqs]
    rfl

private theorem provider_ok (s : Spec.IAP.Schema) (rest : List Char) :
    readProvider ((fmtProvider s).toList ++ rest) = some (s, rest) := by
  cases s with
  | mk reg scopes fields =>
    let afterScopes := ", claims: &[".toList ++ ((joinSep ", " (fields.map fmtClaim)).toList ++ ("] }".toList ++ rest))
    have hsc_room : scopes.length < ((joinSep ", " (scopes.map Native.quote)).toList ++ ']' :: afterScopes).length + 1 := by
      have := joinSep_len_ge Native.quote quote_pos scopes
      rw [← String.length_toList] at this
      simp; omega
    have hsc := sepList_ok quoted Native.quote Contract.Literal.literal quote_ne_rbracket scopes afterScopes _ hsc_room
    have hcl_pos : ∀ c, 0 < (fmtClaim c).length := by
      intro c; simp only [fmtClaim, String.length_append]
      have h : ("Claim { name: ").length = 14 := rfl
      omega
    have hcl_ne : ∀ c, ∃ ch cs, (fmtClaim c).toList = ch :: cs ∧ ch ≠ ']' := by
      intro c
      exact ⟨'C', "laim { name: ".toList ++ (Native.quote c.key).toList ++
        ", source: ".toList ++ (fmtClaimSource c.source).toList ++
        ", kind: ".toList ++ (fmtClaimKind c.kind).toList ++
        ", requires: &[".toList ++ (joinSep ", " (c.needs.map Native.quote)).toList ++ "] }".toList,
        by simp only [fmtClaim, String.toList_append, List.append_assoc]; rfl, by decide⟩
    have hcl_room : fields.length < ((joinSep ", " (fields.map fmtClaim)).toList ++ ']' :: ' ' :: '}' :: rest).length + 1 := by
      have := joinSep_len_ge fmtClaim hcl_pos fields
      rw [← String.length_toList] at this
      simp; omega
    have hcl := sepList_ok readClaim fmtClaim claim_ok hcl_ne fields (' ' :: '}' :: rest) _ hcl_room
    have hmid : "], claims: &[".toList = ']' :: ", claims: &[".toList := rfl
    have hclose : "] }".toList = [']', ' ', '}'] := rfl
    simp only [fmtProvider, readProvider, String.toList_append, List.append_assoc, eat_ok,
      Option.bind_eq_bind, Option.bind_some, Contract.Literal.literal, hmid, List.cons_append]
    rw [hsc]
    simp only [afterScopes, Option.bind_some, eat_ok, hclose, List.cons_append, List.nil_append]
    rw [hcl]
    rfl

/-- End-to-end UTF-8 round-trip for the concrete `site.rs` metadata reader:
    for ANY `d : Input Unit` and ANY arbitrary trailing Rust body `tail`
    (`POLICY_INPUTS`, `SITE` with arbitrary listeners, pools, TLS, headers,
    bundles, `include_bytes!`, etc.), `read` recovers `Metadata.render d`. -/
theorem roundtrip (d : Input Unit) (tail : String) :
    read (renderHeader d ++ tail).toUTF8 = some (Metadata.render d) := by
  have utf (s : String) : String.fromUTF8? s.toUTF8 = some s := by
    have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
    simp only [String.fromUTF8?, h, ↓reduceDIte]
    rfl
  let t := Metadata.render d
  have hhosts_ne : ∀ r, ∃ c cs, (fmtHostRow r).toList = c :: cs ∧ c ≠ ']' := by
    intro r
    exact ⟨'&', "[".toList ++ (joinSep ", " (r.map fmtRoutePolicy)).toList ++ "]".toList,
      by simp only [fmtHostRow, String.toList_append, List.append_assoc]; rfl, by decide⟩
  have hpol_ne : ∀ p, ∃ c cs, (fmtPolicyProvider p).toList = c :: cs ∧ c ≠ ']' := by
    intro p
    cases p with
    | none => exact ⟨'N', "one".toList, rfl, by decide⟩
    | some j =>
      exact ⟨'S', "ome(ProviderId(".toList ++ (toString j).toList ++ "))".toList,
        by simp only [fmtPolicyProvider, String.toList_append, List.append_assoc]; rfl, by decide⟩
  have hprov_ne : ∀ s, ∃ c cs, (fmtProvider s).toList = c :: cs ∧ c ≠ ']' := by
    intro s
    exact ⟨'P', "roviderSchema { name: ".toList ++ (Native.quote s.registration).toList ++
      ", scopes: &[".toList ++ (joinSep ", " (s.requested.map Native.quote)).toList ++
      "], claims: &[".toList ++ (joinSep ", " (s.fields.map fmtClaim)).toList ++ "] }".toList,
      by simp only [fmtProvider, String.toList_append, List.append_assoc]; rfl, by decide⟩
  have hf1 : t.hosts.length < (renderTables t ++ tail).length + 1 := by
    have := fmtBlock_len_ge fmtHostRow t.hosts
    simp only [renderTables, String.length_append]
    omega
  have hf2 : t.policies.length < (renderTables t ++ tail).length + 1 := by
    have := fmtBlock_len_ge fmtPolicyProvider t.policies
    simp only [renderTables, String.length_append]
    omega
  have hf3 : t.providers.length < (renderTables t ++ tail).length + 1 := by
    have := fmtBlock_len_ge fmtProvider t.providers
    simp only [renderTables, String.length_append]
    omega
  let afterHosts := policyHeader.toList ++ (fmtBlock fmtPolicyProvider t.policies).toList ++
    providerHeader.toList ++ (fmtBlock fmtProvider t.providers).toList ++ tail.toList
  let afterPols := providerHeader.toList ++ (fmtBlock fmtProvider t.providers).toList ++ tail.toList
  have h1 := block_ok readHostRow fmtHostRow hostRow_ok hhosts_ne t.hosts afterHosts _ hf1
  have h2 := block_ok readPolicyProvider fmtPolicyProvider policyProvider_ok hpol_ne t.policies afterPols _ hf2
  have h3 := block_ok readProvider fmtProvider provider_ok hprov_ne t.providers tail.toList _ hf3
  change read (renderTables t ++ tail).toUTF8 = some t
  unfold read
  rw [utf]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hsplit : (renderTables t ++ tail).toList =
      fileHeader.toList ++ ((fmtBlock fmtHostRow t.hosts).toList ++ afterHosts) := by
    simp only [renderTables, afterHosts, String.toList_append, List.append_assoc]
  rw [hsplit, eat_ok, Option.bind_some]
  change (block readHostRow _ ((fmtBlock fmtHostRow t.hosts).toList ++ afterHosts)).bind _ = _
  rw [show fmtBlock fmtHostRow t.hosts =
      if t.hosts.isEmpty then "];\n" else "\n" ++ String.join (t.hosts.map fun a => fmtHostRow a ++ ",\n") ++ "];\n" from rfl, h1]
  simp only [afterHosts, List.append_assoc, Option.bind_some, eat_ok]
  have hsplit2 : (fmtBlock fmtPolicyProvider t.policies).toList ++
      (providerHeader.toList ++ ((fmtBlock fmtProvider t.providers).toList ++ tail.toList)) =
      (fmtBlock fmtPolicyProvider t.policies).toList ++ afterPols := by
    simp only [afterPols, List.append_assoc]
  rw [hsplit2, show fmtBlock fmtPolicyProvider t.policies =
      if t.policies.isEmpty then "];\n" else "\n" ++ String.join (t.policies.map fun a => fmtPolicyProvider a ++ ",\n") ++ "];\n" from rfl, h2]
  simp only [afterPols, List.append_assoc, Option.bind_some, eat_ok]
  rw [show fmtBlock fmtProvider t.providers =
      if t.providers.isEmpty then "];\n" else "\n" ++ String.join (t.providers.map fun a => fmtProvider a ++ ",\n") ++ "];\n" from rfl, h3]
  rfl

/-- Composes `SiteText.roundtrip` with `Metadata.decode_render` to recover every
    host's route access bindings and provider schemas directly from `site.rs`. -/
theorem decode_roundtrip {d : Input Unit} {readPat : ReadPattern}
    (wf : NixValid d) (ok : PatternsDefined readPat d) (tail : String) (j : HostId d) :
    (read (renderHeader d ++ tail).toUTF8).bind
      (fun t => Metadata.decode t j.val (routeCount d j) d.policies.length) =
      some (Metadata.erase (meaning wf ok j) (Contract.provider wf)) := by
  rw [roundtrip d tail]
  exact Metadata.decode_render wf ok j

end GateStudy.Contract.SiteText
