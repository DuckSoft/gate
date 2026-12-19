import Contract.Compiler

/- The native predicate generator prints an infix stream. Only a change
   of connective needs parentheses. The target reader has no expression
   tree available. It evaluates left to right, keeping one frame per open
   parenthesis. The claim operations here are total and pure. -/
namespace GateStudy.Contract.Predicate
open GateStudy.Policy GateStudy.Spec.IAP

inductive Token where
  | test (a : Atom)
  | yes
  | left
  | right
  | op (all : Bool)

abbrev Code := List Token

def spelling : Token → String
  | .test (.subject v) => "_claims.subject(" ++ Native.quote v ++ ")"
  | .test (.member i v) => "_claims.contains(" ++ toString i ++ ", " ++ Native.quote v ++ ")"
  | .yes => "true"
  | .left => "("
  | .right => ")"
  | .op all => if all then " && " else " || "

def text (code : Code) := String.join (code.map spelling)

def wrap (parent : Option Bool) (op : Bool) (code : Code) :=
  if parent.any (· != op) then [.left] ++ code ++ [.right] else code

def emit (parent : Option Bool) : Expr → Code
  | .atom a => [.test a]
  | .both a b => wrap parent true (emit (some true) a ++ [.op true] ++ emit (some true) b)
  | .either a b => wrap parent false (emit (some false) a ++ [.op false] ++ emit (some false) b)

private theorem text_append (a b : Code) : text (a ++ b) = text a ++ text b := by
  simp [text, String.join_append]

private theorem text_one (x : Token) : text [x] = spelling x := by
  simp [text]

private theorem text_wrap (p : Option Bool) (op : Bool) (code : Code) :
    text (wrap p op code) = Native.group p op (text code) := by
  unfold wrap Native.group
  split <;> simp only [text_append, text_one, spelling]

theorem print_expr (p : Option Bool) (x : Expr) :
    text (emit p x) = Native.predicate p x := by
  induction x generalizing p with
  | atom a => cases a <;> simp [emit, Native.predicate, text_one, spelling]
  | both a b ih jh | either a b ih jh =>
    simp only [emit, text_wrap, text_append, text_one, spelling, ih, jh, Native.predicate]
    rfl

inductive Frame where
  | start
  | pending (all lhs : Bool)
  | value (v : Bool)

def combine (all x y : Bool) := if all then x && y else x || y

-- The Option layer reports malformed instruction sequences.
abbrev State := Option (Frame × List Frame)

def feed : Frame → Bool → Option Frame
  | .start, v => some (.value v)
  | .pending op a, b => some (.value (combine op a b))
  | .value _, _ => none

def step (s : Snapshot) (state : State) (t : Token) : State := do
  let (f, stack) ← state
  match t with
  | .test a => return (← feed f (read s a), stack)
  | .yes => return (← feed f true, stack)
  | .left => return (.start, f :: stack)
  | .right =>
    let .value v := f | none
    let last :: rest := stack | none
    return (← feed last v, rest)
  | .op op =>
    let .value v := f | none
    return (.pending op v, stack)

def execute (s : Snapshot) (code : Code) : Option Bool :=
  match code.foldl (step s) (some (.start, [])) with
  | some (.value v, []) => some v
  | _ => none

-- Outside an unparenthesized expression there is either no operator or
-- a pending operator of the same kind. Reassociation uses only this fact.
private def beginFrame (p : Option Bool) (lhs : Bool) : Frame :=
  match p with
  | none => .start
  | some op => .pending op lhs

private def applyLeft (p : Option Bool) (lhs rhs : Bool) :=
  match p with
  | none => rhs
  | some op => combine op lhs rhs

private def Runs (s : Snapshot) (p : Option Bool) (code : Code) (answer : Bool) : Prop :=
  ∀ q : Option Bool, q = none ∨ q = p → ∀ (lhs : Bool) (stack : List Frame),
    code.foldl (step s) (some (beginFrame q lhs, stack)) =
      some (.value (applyLeft q lhs answer), stack)

private theorem join (s : Snapshot) (p : Option Bool) (op a b : Bool) (x y : Code)
    (hx : Runs s (some op) x a) (hy : Runs s (some op) y b) :
    Runs s p (wrap p op (x ++ [.op op] ++ y)) (combine op a b) := by
  have bare : Runs s (some op) (x ++ [.op op] ++ y) (combine op a b) := by
    intro q hq lhs stack
    rw [List.foldl_append, List.foldl_append, hx q hq lhs stack]
    change y.foldl (step s) (some (beginFrame (some op) (applyLeft q lhs a), stack)) = _
    rw [hy _ (.inr rfl) _ _]
    rcases hq with rfl | rfl
    · rfl
    · cases op <;> cases lhs <;> cases a <;> cases b <;> rfl
  intro q hq lhs stack
  unfold wrap
  split
  · rw [List.foldl_append, List.foldl_append]
    rw [show [Token.left].foldl (step s) (some (beginFrame q lhs, stack)) =
      some (beginFrame none false, beginFrame q lhs :: stack) from rfl]
    rw [bare none (.inl rfl) _ _]
    cases q <;> rfl
  · rename_i same
    apply bare q _ lhs stack
    rcases hq with rfl | rfl
    · exact .inl rfl
    · cases q with
      | none => exact .inl rfl
      | some prev =>
        have eq : prev = op := by simpa using same
        exact .inr (congrArg some eq)

private theorem runs_emit (s : Snapshot) (p : Option Bool) (x : Expr) :
    Runs s p (emit p x) (eval s x) := by
  induction x generalizing p with
  | atom a => intro q _ _ _; cases q <;> rfl
  | both a b ih jh => exact join s p true _ _ _ _ (ih _) (jh _)
  | either a b ih jh => exact join s p false _ _ _ _ (ih _) (jh _)

theorem execute_emit (s : Snapshot) (x : Expr) :
    execute s (emit none x) = some (eval s x) := by
  have h := runs_emit s none x none (.inl rfl) false []
  unfold execute
  simp only [beginFrame, applyLeft] at h
  rw [h]

structure Case where
  id : Nat
  provider : Nat
  body : Code

def emitCase (a : Native.Arm) : Case :=
  ⟨a.id, a.provider, match a.test with
    | .loginOnly => [.yes]
    | .require x => emit none x⟩

def line (c : Case) := s!"({c.id}, {c.provider}) => {text c.body},\n"
def file (cases : List Case) := (Native.moduleSource (cases.map line)).toUTF8

def run (id client : Nat) (s : Snapshot) : List Case → Option Bool
  | [] => some false
  | c :: rest => if c.id = id ∧ c.provider = client then execute s c.body
                 else run id client s rest

theorem line_correct (a : Native.Arm) : line (emitCase a) = Native.armSource a := by
  cases a with
  | mk i k cond =>
    cases cond with
    | loginOnly => simp [line, emitCase, Native.armSource, text_one, spelling]
    | require x => simp [line, emitCase, Native.armSource, print_expr]

theorem run_correct (id client : Nat) (s : Snapshot) (arms : List Native.Arm) :
    run id client s (arms.map emitCase) = some (Native.run id client s arms) := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | mk i k cond =>
      by_cases hits : id = i ∧ client = k
      · rcases hits with ⟨rfl,rfl⟩
        cases cond with
        | loginOnly => simp [run, Native.run, emitCase]; rfl
        | require x => simp [run, Native.run, emitCase, execute_emit, Native.result]
      · have skip : ¬(i = id ∧ k = client) := fun h => hits ⟨h.1.symm, h.2.symm⟩
        simp [run, Native.run, emitCase, hits, skip, ih]

variable {α : Type} {d : Input α}

def code (wf : NixValid d) := (generate wf).map emitCase

/-- For every symbolic input the token program both prints the full Lean
    reference source and executes without a malformed stack. No assumption
    about a file passing a comparison occurs in this theorem. -/
theorem generate_total (wf : NixValid d) :
    file (code wf) = source wf ∧
    ∀ id client s, run id client s (code wf) =
      some ((Native.lookup (table wf) id).any
        (fun r => client == r.provider && Native.result s r.binding.resolved)) := by
  constructor
  · have eq : line ∘ emitCase = Native.armSource := funext line_correct
    simp only [file, code, List.map_map, eq, source, Native.render]
  · intro id client s
    rw [code, run_correct, generate, Native.dispatch_correct]

theorem named_oidc (wf : NixValid d) (i : Index d) {key : String} {x : Condition Allow}
    (h : (d.policies.get i).kind = .oidc key x) :
    ∃ c ∈ d.clients, c.schema.registration = key ∧
      ∀ client (s : Session), s.schema = c.schema →
        run i.val client s.slots (code wf) =
          some (client == d.providers.idxOf key && match named x with
            | .loginOnly => true
            | .require p => evalNamed c s p) := by
  obtain ⟨c, mem, reg, correct⟩ := generate_oidc wf i h
  exact ⟨c, mem, reg, fun client s same =>
    (run_correct i.val client s.slots (generate wf)).trans (congrArg some (correct client s same))⟩

end GateStudy.Contract.Predicate
