import Proof.Composition

/- Small kernel-reduced examples and executable regression tests for the
   specification. The Thompson programs are supplied here, not parsed. -/
namespace GateStudy.Examples
open Spec Spec.Path Spec.Routing Spec.IAP

example : canon (bytes "/%41/é/%3f") = some (bytes "/A/%C3%A9/%3F") := by decide +kernel
example : canon (bytes "/a.b/") = some (bytes "/a.b/") := by decide +kernel

#guard ["/a//b", "/a/.", "/a/%2e.", "/%2f", "/%5C", "/%25", "/%00", "/%",
  "/%zz", "/foo?query", "a", ""].all (fun p => (canon (bytes p)).isNone)

example : segment (literal "/ap") (bytes "/api") = false := by decide +kernel
example : (matchRule (bytes "/api") ⟨.prefixPath "/", ["/ap"]⟩).isSome = false := by
  decide +kernel

-- A single-byte unanchored pattern. A later start in the first pattern
-- beats an earlier start in the second, because route order wins first.
def letter (b : UInt8) : Regex.Program :=
  ⟨4, 0, fun pc => match pc.val with
    | 0 => .save 0 1
    | 1 => .byte b b 2
    | 2 => .save 1 3
    | _ => .accept⟩

def letters : Rules 2 := fun i =>
  ⟨.pattern (letter (if i = 0 then 98 else 97)) [0], []⟩

example : select letters (bytes "/abb") = .hit 0 [some ⟨2,3⟩] := by decide +kernel

-- ^/(a)?(b*)$ with participating group 2 even when the loop is empty.
def optional : Regex.Program :=
  ⟨14, 0, fun pc => match pc.val with
    | 0 => .beginPath 1
    | 1 => .save 0 2
    | 2 => .byte 47 47 3
    | 3 => .fork 4 7
    | 4 => .save 2 5
    | 5 => .byte 97 97 6
    | 6 => .save 3 7
    | 7 => .save 4 8
    | 8 => .fork 9 10
    | 9 => .byte 98 98 8
    | 10 => .save 5 11
    | 11 => .endPath 12
    | 12 => .save 1 13
    | _ => .accept⟩

def optRules : Rules 1 := fun _ => ⟨.pattern optional [0,1,2], []⟩

#guard select optRules (bytes "/") == .hit 0 [some ⟨0,1⟩, none, some ⟨1,1⟩]
#guard select optRules (bytes "/abbb") == .hit 0 [some ⟨0,5⟩, some ⟨1,2⟩, some ⟨2,5⟩]
#guard select optRules (bytes "/baa") == .miss

-- An accepting path without the requested whole-match tags is invalid.
-- Its selection must not be treated as a miss, even with a public prefix.
def invalid : Rules 2 := fun i => if i = 0 then ⟨.prefixPath "/", []⟩
  else ⟨.pattern ⟨1, 0, fun _ => .accept⟩ [0], []⟩

example : select invalid [47] = .invalid 1 := by decide +kernel

def company : Client :=
  ⟨⟨"company", ["openid", "profile"],
    [⟨"department", .userInfo, .str, ["profile"]⟩, ⟨"teams", .idToken, .strs, []⟩]⟩,
    some "teams"⟩

def finance : Named :=
  branch true (.either (.group "ops") (.claim "sub" "owner")) [.claim "department" "finance"]

def operators : Binding :=
  (bindPolicy company (.require finance)).get (by decide +kernel)

def login : Binding := (bindPolicy company .loginOnly).get (by decide +kernel)

def docs : Documents
  | .userInfo, "department" => .str "finance"
  | .idToken, "teams" => .arr [some "ops"]
  | _, _ => .missingOrOther

def session (g : Grants) : Session := ⟨company.schema, "user", evidence company.schema docs g⟩
def alice := session ⟨none, none⟩
def narrowed := session ⟨none, some ["openid"]⟩

#guard (bindPolicy company (.require (.either (.group "ops") (.claim "unknown" "x")))).isNone
#guard (bindPolicy { company with group := none } (.require (.group "ops"))).isNone
#guard (bindPolicy { company with group := some "department" } .loginOnly).isNone
#guard authorize login .anonymous == .unauthenticated
#guard authorize login (.authenticated narrowed) == .allowed
#guard authorize operators (.authenticated alice) == .allowed
#guard viaTape operators alice == some true
#guard viaTape operators narrowed == some false
#guard authorize operators (.authenticated narrowed) == .denied
#guard authorize operators (.authenticated (session ⟨some ["openid"], none⟩)) == .denied
#guard authorize operators (.authenticated { alice with schema.registration := "other" }) == .denied
#guard authorize operators (.authenticated { alice with subject := "owner", values := fun _ => [] }) == .denied

-- ^/reports/([0-9]+)$
def reports : Regex.Program :=
  ⟨18, 0, fun pc => match pc.val with
    | 0 => .beginPath 1
    | 1 => .save 0 2
    | 2 => .byte 47 47 3
    | 3 => .byte 114 114 4
    | 4 => .byte 101 101 5
    | 5 => .byte 112 112 6
    | 6 => .byte 111 111 7
    | 7 => .byte 114 114 8
    | 8 => .byte 116 116 9
    | 9 => .byte 115 115 10
    | 10 => .byte 47 47 11
    | 11 => .save 2 12
    | 12 => .byte 48 57 13
    | 13 => .fork 12 14
    | 14 => .save 3 15
    | 15 => .endPath 16
    | 16 => .save 1 17
    | _ => .accept⟩

def site (exclude : List String := []) : Site 4 2 String where
  routes i := match i.val with
    | 0 => ⟨⟨.prefixPath "/", []⟩, .unrestricted, "home"⟩
    | 1 => ⟨⟨.prefixPath "/reports", []⟩, .unrestricted, "index"⟩
    | 2 => ⟨⟨.pattern reports [1], exclude⟩, .policy 1, "/private/$1"⟩
    | _ => ⟨⟨.exact "/reports/0", []⟩, .policy 0, "summary"⟩
  policies k := if k = 0 then .forwardAuth else .oidc operators

def context (who : Identity) : Context 4 2 where
  guards _ := true
  external _ := .denied
  identity _ := who

def report := bytes "/reports/42"
def signedIn := context (.authenticated alice)

#guard decidePath site signedIn report == .permit 2 "/private/$1" [some ⟨9,11⟩]
#guard decidePath site (context (.authenticated narrowed)) report == .refused 2 .denied
#guard decidePath site (context .anonymous) report == .refused 2 .unauthenticated
#guard decidePath site (context .unavailable) report == .refused 2 .unavailable
#guard decidePath site { signedIn with guards := fun _ => false } report == .blocked 2
#guard decidePath (site ["/reports/4"]) (context .anonymous) report == .permit 1 "index" []
#guard decidePath site signedIn (bytes "/reports/0") == .refused 3 .denied
#guard decidePath site (context .anonymous) (bytes "/reportsX") == .permit 0 "home" []
#guard decidePath site signedIn (bytes "/reports/..") == .invalidPath

end GateStudy.Examples
