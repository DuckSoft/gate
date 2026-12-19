import Native

/- Reconstruct a complete Rust module independently of the Rust printer.
   A match is checked byte for byte, including the reader interface, literal
   escapes and final denial. This is not a semantics for arbitrary Rust. -/
namespace GateStudy.Native
open GateStudy.Policy GateStudy.Spec.IAP

def escape (c : Char) : String :=
  if c == '"' || c == '\\' then "\\".push c
  else if 32 ≤ c.toNat ∧ c.toNat ≤ 126 then String.singleton c
  else "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"

def quote (s : String) : String :=
  (s.foldl (fun str c => str ++ escape c) "\"").push '"'

def group (parent : Option Bool) (op : Bool) (s : String) : String :=
  if parent.any (· != op) then "(" ++ s ++ ")" else s

def predicate (parent : Option Bool) : Expr → String
  | .atom (.subject v) => "_claims.subject(" ++ quote v ++ ")"
  | .atom (.member i v) => "_claims.contains(" ++ toString i ++ ", " ++ quote v ++ ")"
  | .both l r => group parent true
      (predicate (some true) l ++ " && " ++ predicate (some true) r)
  | .either l r => group parent false
      (predicate (some false) l ++ " || " ++ predicate (some false) r)

def armSource (a : Arm) : String :=
  let body := match a.test with
    | .loginOnly => "true"
    | .require p => predicate none p
  s!"({a.id}, {a.provider}) => {body},\n"

def interface : String := "#[allow(dead_code)]\npub trait Claims {\n" ++
    "fn subject(&self, value: &str) -> bool;\n" ++
    "fn contains(&self, slot: usize, value: &str) -> bool;\n}\n"

def emptyModule : String :=
  interface ++ "pub fn decide<C: Claims>(_: usize, _: usize, _: &C) -> bool { false }\n"

def matchHeader : String :=
  interface ++
    "#[allow(clippy::eq_op, clippy::nonminimal_bool, clippy::match_like_matches_macro)]\n" ++
    "pub fn decide<C: Claims>(id: usize, provider: usize, _claims: &C) -> bool {\n" ++
    "match (id, provider) {\n"

def matchFooter : String := "_ => false,\n}\n}\n"

def moduleSource (lines : List String) : String :=
  if lines.isEmpty then emptyModule
  else matchHeader ++ String.join lines ++ matchFooter

def render (program : List Arm) : String :=
  moduleSource (program.map armSource)

def accepts (t : Table) (file : ByteArray) : Bool :=
  decide (file = (render (arms t 0)).toUTF8)

/-- Acceptance exhibits a correct program with these exact printed bytes.
    To lift this to execution one still needs the semantics of the emitted
    Rust and the correspondence of the concrete slot reader. -/
theorem accepted_program (t : Table) (file : ByteArray) (ok : accepts t file) :
    ∃ program, file = (render program).toUTF8 ∧
      (∀ id provider s, run id provider s program =
        (lookup t id).any (fun r => provider == r.provider && result s r.binding.resolved)) ∧
      (∀ id row, lookup t id = some row → ∀ s : Session, s.schema = row.binding.client.schema →
        run id row.provider s.slots program = allows row.binding s) := by
  refine ⟨arms t 0, ?_, fun id provider s => dispatch_correct id provider s t,
    fun _ _ h s => named_correct h s⟩
  simpa [accepts] using ok

end GateStudy.Native
