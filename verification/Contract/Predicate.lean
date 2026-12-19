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

/-- A false conjunction or true disjunction no longer needs its operand.
    A skipped parenthesized expression is still consumed for balance. -/
def blocked : Frame → Bool
  | .pending op lhs => op != lhs
  | _ => false

def skip (f : Frame) (stack : List Frame) := blocked f || stack.any blocked

def step (s : Snapshot) (state : State) (t : Token) : State := do
  let (f, stack) ← state
  match t with
  | .test a => return (← feed f (if skip f stack then false else read s a), stack)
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

/-- The ordered list of calls to the Claims interface, including duplicates. -/
def reads (s : Snapshot) : Expr → List Atom
  | .atom a => [a]
  | .both x y => reads s x ++ if eval s x then reads s y else []
  | .either x y => reads s x ++ if eval s x then [] else reads s y

def trace (s : Snapshot) (st : State) : Code → List Atom
  | [] => []
  | t :: ts =>
    let rest := trace s (step s st t) ts
    match st,t with
    | some (f,stack),.test a => if skip f stack then rest else a :: rest
    | _,_ => rest

private theorem trace_append (s : Snapshot) (st : State) (x y : Code) :
    trace s st (x ++ y) = trace s st x ++ trace s (x.foldl (step s) st) y := by
  induction x generalizing st with
  | nil => rfl
  | cons t xs ih =>
    simp only [List.cons_append,trace,ih,List.foldl_cons]
    cases st with
    | none => rfl
    | some z =>
      obtain ⟨f,stack⟩ := z
      cases t <;> try rfl
      by_cases h : skip f stack <;> simp [h]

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
      some (.value (applyLeft q lhs (if stack.any blocked then false else answer)), stack)

private theorem join (s : Snapshot) (p : Option Bool) (op a b : Bool) (x y : Code)
    (hx : Runs s (some op) x a) (hy : Runs s (some op) y b) :
    Runs s p (wrap p op (x ++ [.op op] ++ y)) (combine op a b) := by
  have bare : Runs s (some op) (x ++ [.op op] ++ y) (combine op a b) := by
    intro q hq lhs stack
    rw [List.foldl_append, List.foldl_append, hx q hq lhs stack]
    change y.foldl (step s) (some (beginFrame (some op) (applyLeft q lhs (if stack.any blocked then false else a)), stack)) = _
    rw [hy _ (.inr rfl) _ _]
    rcases hq with rfl | rfl <;> cases stack.any blocked <;>
      cases op <;> cases lhs <;> rfl
  intro q hq lhs stack
  unfold wrap
  split
  · rw [List.foldl_append, List.foldl_append]
    rw [show [Token.left].foldl (step s) (some (beginFrame q lhs, stack)) =
      some (beginFrame none false, beginFrame q lhs :: stack) from rfl]
    rw [bare none (.inl rfl) _ _]
    cases q with
    | none => rfl
    | some prev =>
      cases prev <;> cases lhs <;> rfl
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
  | atom a =>
    intro q _ lhs stack
    cases q with
    | none => rfl
    | some op => cases op <;> cases lhs <;> rfl
  | both a b ih jh => exact join s p true _ _ _ _ (ih _) (jh _)
  | either a b ih jh => exact join s p false _ _ _ _ (ih _) (jh _)

theorem execute_emit (s : Snapshot) (x : Expr) :
    execute s (emit none x) = some (eval s x) := by
  have h := runs_emit s none x none (.inl rfl) false []
  unfold execute
  simp [beginFrame, applyLeft] at h
  rw [h]

private def Visits (s : Snapshot) (p : Option Bool) (code : Code) (xs : List Atom) :=
  ∀ q : Option Bool, q = none ∨ q = p → ∀ (lhs : Bool) (stack : List Frame),
    trace s (some (beginFrame q lhs,stack)) code =
      if skip (beginFrame q lhs) stack then [] else xs

private theorem visits_join (s : Snapshot) (p : Option Bool) (op : Bool) (a b : Expr)
    (ih : Visits s (some op) (emit (some op) a) (reads s a))
    (jh : Visits s (some op) (emit (some op) b) (reads s b)) :
    Visits s p (wrap p op (emit (some op) a ++ [.op op] ++ emit (some op) b))
      (reads s a ++ if eval s a = op then reads s b else []) := by
  have bare : Visits s (some op) (emit (some op) a ++ [.op op] ++ emit (some op) b)
      (reads s a ++ if eval s a = op then reads s b else []) := by
    intro q hq lhs stack
    rw [List.append_assoc,trace_append,ih q hq,runs_emit s _ a q hq]
    change _ ++ trace s (some (beginFrame (some op)
      (applyLeft q lhs (if stack.any blocked then false else eval s a)),stack))
      (emit (some op) b) = _
    rw [jh _ (.inr rfl)]
    rcases hq with rfl | rfl <;> cases op <;> cases lhs <;>
      cases st : stack.any blocked <;> cases e : eval s a <;>
      simp [skip,beginFrame,blocked,applyLeft,combine,st]
  intro q hq lhs stack
  unfold wrap
  split
  · rw [List.append_assoc,List.singleton_append]; simp only [trace]
    rw [trace_append]
    rw [show step s (some (beginFrame q lhs,stack)) .left =
        some (beginFrame none false,beginFrame q lhs :: stack) from rfl,
      bare none (.inl rfl)]
    have stop (st : State) : trace s st [.right] = [] := by cases st <;> rfl
    rw [stop,List.append_nil]
    rfl
  · rename_i same
    apply bare q _ lhs stack
    rcases hq with rfl | rfl
    · exact .inl rfl
    · cases q with
      | none => exact .inl rfl
      | some prev =>
        have eq : prev = op := by simpa using same
        exact .inr (congrArg some eq)

private theorem visits (s : Snapshot) (p : Option Bool) (x : Expr) :
    Visits s p (emit p x) (reads s x) := by
  induction x generalizing p with
  | atom a => intro q _ lhs stack; simp only [emit,trace,reads]
  | both a b ih jh => exact visits_join s p true a b (ih _) (jh _)
  | either a b ih jh =>
    have h := visits_join s p false a b (ih _) (jh _)
    rw [reads,emit]
    cases e : eval s a <;> simpa [e] using h

theorem trace_emit (s : Snapshot) (x : Expr) :
    trace s (some (.start,[])) (emit none x) = reads s x :=
  visits s none x none (.inl rfl) false []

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

def dispatchCase {β : Type} (id client : Nat) (miss : β) (hit : Code → β) : List Case → β
  | [] => miss
  | c :: rest => if c.id = id ∧ c.provider = client then hit c.body
                 else dispatchCase id client miss hit rest

def run (id client : Nat) (s : Snapshot) :=
  dispatchCase id client (some false) (execute s)

def calls (id client : Nat) (s : Snapshot) :=
  dispatchCase id client [] (trace s (some (.start,[])))

def observed (s : Snapshot) (client : Nat) (r : Option Native.Row) : List Atom :=
  match r with
  | none => []
  | some row =>
    if row.provider = client then
      match row.binding.resolved with
      | .loginOnly => []
      | .require x => reads s x
    else []

private theorem earlier {id start : Nat} (h : id < start) (client : Nat) (s : Snapshot)
    (t : Native.Table) : calls id client s ((Native.arms t start).map emitCase) = [] := by
  unfold calls
  induction t generalizing start with
  | nil => rfl
  | cons head rest ih =>
    cases head <;> simp [Native.arms,dispatchCase,emitCase,(Nat.ne_of_lt h).symm,
      ih (Nat.lt_succ_of_lt h)]

private theorem at_slot (i client : Nat) (s : Snapshot) (t : Native.Table) (start : Nat) :
    calls (start + i) client s ((Native.arms t start).map emitCase) =
      observed s client (Native.lookup t i) := by
  induction t generalizing start i with
  | nil => simp [Native.arms,Native.lookup,calls,dispatchCase,observed]
  | cons head rest ih =>
    cases i with
    | zero =>
      have skip := earlier (Nat.lt_succ_self start) client s rest
      cases head with
      | none => exact skip
      | some row =>
        unfold calls at skip ⊢
        by_cases eq : row.provider = client
        · cases h : row.binding.resolved <;>
            simp [Native.arms,Native.lookup,dispatchCase,emitCase,observed,eq,h,trace_emit,trace]
        · simp [Native.arms,Native.lookup,dispatchCase,emitCase,observed,eq,skip]
    | succ i =>
      have step : start + (i + 1) = start + 1 + i := by omega
      unfold calls at ih ⊢
      cases head <;> simp [Native.arms,dispatchCase,emitCase,step,
        show start ≠ start + 1 + i by omega, ih,Native.lookup]

theorem calls_correct (id client : Nat) (s : Snapshot) (t : Native.Table) :
    calls id client s ((Native.arms t 0).map emitCase) =
      observed s client (Native.lookup t id) := by
  simpa using at_slot id client s t 0

theorem line_correct (a : Native.Arm) : line (emitCase a) = Native.armSource a := by
  cases a with
  | mk i k cond =>
    cases cond with
    | loginOnly => simp [line, emitCase, Native.armSource, text_one, spelling]
    | require x => simp [line, emitCase, Native.armSource, print_expr]

theorem run_correct (id client : Nat) (s : Snapshot) (arms : List Native.Arm) :
    run id client s (arms.map emitCase) = some (Native.run id client s arms) := by
  unfold run
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | mk i k cond =>
      by_cases hits : id = i ∧ client = k
      · rcases hits with ⟨rfl,rfl⟩
        cases cond with
        | loginOnly => simp [dispatchCase, Native.run, emitCase]; rfl
        | require x => simp [dispatchCase, Native.run, emitCase, execute_emit, Native.result]
      · have skip : ¬(i = id ∧ k = client) := fun h => hits ⟨h.1.symm, h.2.symm⟩
        simp [dispatchCase, Native.run, emitCase, hits, skip, ih]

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
