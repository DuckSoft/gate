-- Adapted from the Gate verification study in issue #35, comment 7865532786.
import Std

/-! Positive policies on a validated, provider-bound snapshot. The code
    below is a design model. It is not extracted from the Rust daemon. -/
namespace GateStudy.Policy

abbrev Scopes := List String

-- Only a *required* scope is tested. The schema validator must ensure
-- all requirements are in the configured request.
def granted (s : Option Scopes) (x : String) : Bool :=
  match s with
  | none => true
  | some xs => xs.contains x

def eligible (needs : Scopes) (original current : Option Scopes) : Bool :=
  needs.all fun x => granted original x && granted current x

theorem initial_cap {needs : Scopes} {original current : Option Scopes}
    (allow : eligible needs original current) :
    ∀ x ∈ needs, granted original x = true ∧ granted current x = true :=
  fun x mem => Bool.and_eq_true_iff.mp (List.all_eq_true.mp allow x mem)

theorem scope_shrink {needs : Scopes} {o c o' c' : Option Scopes}
    (ho : ∀ x, granted o' x = true → granted o x = true)
    (hc : ∀ x, granted c' x = true → granted c x = true)
    (h : eligible needs o' c') : eligible needs o c := by
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨a,b⟩ := initial_cap h x mem
  exact Bool.and_eq_true_iff.mpr ⟨ho x a, hc x b⟩

-- These inputs abstract a top-level lookup in an *already validated*
-- source document. Whole-document failures belong outside this function.
inductive Kind where | str | strs deriving DecidableEq
inductive Raw where
  | missingOrOther
  | str (s : String)
  | arr (xs : List (Option String)) -- none means a non-string element

def extract : Kind → Raw → List String
  | .str, .str s => [s]
  | .strs, .arr xs =>
    if xs.length ≤ 4096 then (xs.mapM id).getD [] else []
  | _, _ => []

-- Slot numbers are local to a fixed client and a fixed extraction schema.
inductive Atom where
  | subject (expected : String)
  | member (slot : Nat) (expected : String)

structure Snapshot where
  subject : String
  values : Nat → List String

def read (s : Snapshot) : Atom → Bool
  | .subject expected => s.subject == expected
  | .member i expected => (s.values i).contains expected

def Shrinks (weaker stronger : Snapshot) : Prop :=
  weaker.subject = stronger.subject ∧
  ∀ i x, x ∈ weaker.values i → x ∈ stronger.values i

structure Field where
  kind : Kind
  needs : Scopes

def snapshot (subject : String) (schema : Nat → Field) (doc : Nat → Raw)
    (o c : Option Scopes) : Snapshot :=
  ⟨subject, fun i => if eligible (schema i).needs o c
                    then extract (schema i).kind (doc i) else []⟩

theorem extraction_shrinks (subject : String) (schema : Nat → Field) (doc : Nat → Raw)
    {o c o' c' : Option Scopes}
    (ho : ∀ x, granted o' x = true → granted o x = true)
    (hc : ∀ x, granted c' x = true → granted c x = true) :
    Shrinks (snapshot subject schema doc o' c') (snapshot subject schema doc o c) := by
  refine ⟨rfl, ?_⟩
  intro i x h
  simp [snapshot] at h ⊢
  exact ⟨scope_shrink ho hc h.1, h.2⟩

-- Nonempty all / any are folded to binary connectives.
inductive Expr where
  | atom (a : Atom)
  | both (p q : Expr)
  | either (p q : Expr)

def eval (s : Snapshot) : Expr → Bool
  | .atom a => read s a
  | .both p q => eval s p && eval s q
  | .either p q => eval s p || eval s q

theorem positive (p : Expr) {weak strong : Snapshot} (h : Shrinks weak strong) :
    eval weak p = true → eval strong p = true := by
  induction p with
  | atom a =>
    cases a with
    | subject v => simp [eval, read, h.1]
    | member i v => simpa [eval, read] using h.2 i v
  | both p q hp hq =>
    simp only [eval, Bool.and_eq_true]
    exact fun ⟨a, b⟩ => ⟨hp a, hq b⟩
  | either p q hp hq =>
    simp only [eval, Bool.or_eq_true]
    exact Or.imp hp hq

-- An omitted condition is login-only. No session is always denied here.
def authorize : Option Snapshot → Option Expr → Bool
  | none, _ => false
  | some _, none => true
  | some s, some p => eval s p

theorem deny_preserved (p : Option Expr) {weak strong : Snapshot} (h : Shrinks weak strong)
    (denied : authorize (some strong) p = false) : authorize (some weak) p = false := by
  cases p with
  | none => simp [authorize] at denied
  | some e =>
    cases hc : eval weak e with
    | false => exact hc
    | true =>
      have also := positive e h hc
      simp [authorize, also] at denied

-- Short-circuit code. A skip of zero enters the next instruction.
-- Relative distances count instructions in the *remaining* tape.
inductive Jump where
  | stop (answer : Bool)
  | skip (count : Nat)

structure Instruction where
  arg : Atom
  yes : Jump
  no : Jump

abbrev Code := List Instruction

def run (s : Snapshot) : Code → Jump → Option Bool
  | _, .stop b => some b
  | [], .skip _ => none
  | i :: tail, .skip 0 => run s tail (if read s i.arg then i.yes else i.no)
  | _ :: tail, .skip (n+1) => run s tail (.skip n)

def shift (n : Nat) : Jump → Jump
  | .stop b => .stop b
  | .skip d => .skip (n+d)

theorem skip_block (s : Snapshot) (block tail : Code) (j : Jump) :
    run s (block ++ tail) (shift block.length j) = run s tail j := by
  cases j with
  | stop b => simp [shift, run]
  | skip d =>
    simp only [shift]
    induction block with
    | nil => simp
    | cons i xs ih =>
      simp only [List.cons_append, List.length_cons, Nat.succ_add, run, ih]

def compile : Expr → Jump → Jump → Code
  | .atom a, yes, no => [⟨a, yes, no⟩]
  | .both p q, yes, no =>
    let r := compile q yes no
    compile p (.skip 0) (shift r.length no) ++ r
  | .either p q, yes, no =>
    let r := compile q yes no
    compile p (shift r.length yes) (.skip 0) ++ r

def leaves : Expr → Nat
  | .atom _ => 1
  | .both p q | .either p q => leaves p + leaves q

theorem linear_size (p : Expr) (yes no : Jump) :
    (compile p yes no).length = leaves p := by
  induction p generalizing yes no <;> simp_all [compile, leaves]

-- Stronger than evaluation at a fixed pair of exits. Both continuations
-- can point to arbitrary code after the compiled block.
theorem compile_block (s : Snapshot) (p : Expr) (yes no : Jump) (tail : Code) :
    run s (compile p yes no ++ tail) (.skip 0) =
    run s tail (if eval s p then yes else no) := by
  induction p generalizing yes no tail with
  | atom a => cases h : read s a <;> simp [compile, eval, run, h]
  | both p q hp hq =>
    simp only [compile, List.append_assoc, hp]
    cases h : eval s p <;> simp [eval, h, skip_block, hq]
  | either p q hp hq =>
    simp only [compile, List.append_assoc, hp]
    cases h : eval s p <;> simp [eval, h, skip_block, hq]

theorem compiler_correct (s : Snapshot) (p : Expr) :
    run s (compile p (.stop true) (.stop false)) (.skip 0) = some (eval s p) := by
  have h := compile_block s p (.stop true) (.stop false) []
  cases e : eval s p <;> simpa [e, run] using h

-- Three concrete reasons to avoid stronger claims.
example : eligible ["a"] (some ["a"]) (some []) = false := by decide
example : eligible ["a"] (some ["a"]) none = true := by decide
example : extract .strs (.arr [some "admin", none]) = [] := by decide
example : extract .strs (.arr [some "admin"]) = ["admin"] := by decide
example : authorize none none = false := by decide

end GateStudy.Policy
