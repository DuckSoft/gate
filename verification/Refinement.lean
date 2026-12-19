import Policy

/- From the n-ary selector to a cursor in a forward-only instruction list.
   The Rust code and its native expression printer are tested separately. -/
namespace GateStudy.Policy

def combine (all : Bool) : Expr → Expr → Expr :=
  if all then .both else .either

-- A nonempty ordered list, with the head supplied separately.
def normalize (all : Bool) (p : Expr) : List Expr → Expr
  | [] => p
  | q :: qs => combine all p (normalize all q qs)

theorem normalize_correct (s : Snapshot) (all : Bool) (p : Expr) (ps : List Expr) :
    eval s (normalize all p ps) =
    if all then (p :: ps).all (eval s) else (p :: ps).any (eval s) := by
  induction ps generalizing p with
  | nil => cases all <;> simp [normalize]
  | cons q qs ih =>
    cases all <;> simp [normalize, combine, eval, ih]

-- The extraction order is the single source of slot numbers. The checker
-- rejects an absent name (idxOf = length) and duplicate schema entries.
def byName (subject : String) (fields : List String)
    (values : String → List String) : Snapshot :=
  ⟨subject, fun i => (fields[i]?.map values).getD []⟩

theorem slot_agreement (subject : String) (fields : List String)
    (values : String → List String) (key literal : String)
    (valid : fields.idxOf key < fields.length) :
    read (byName subject fields values) (.member (fields.idxOf key) literal) =
    (values key).contains literal := by
  simp [read, byName, List.getElem?_eq_getElem valid, List.getElem_idxOf valid]

-- Model the runner by an absolute PC and at most one step per instruction.
def indexed (s : Snapshot) (code : Code) (pc : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 => do
    let i ← code[pc]?
    match (if read s i.arg then i.yes else i.no) with
    | .stop b => some b
    | .skip n => indexed s code (pc + 1 + n) fuel

theorem skip_drop (s : Snapshot) (code : Code) (n : Nat) :
    run s code (.skip n) = run s (code.drop n) (.skip 0) := by
  induction n generalizing code with
  | zero => simp
  | succ n ih => cases code <;> simp [run, ih]

theorem indexed_correct (s : Snapshot) (code : Code) (pc fuel : Nat)
    (enough : code.length ≤ pc + fuel) :
    indexed s code pc fuel = run s (code.drop pc) (.skip 0) := by
  induction fuel generalizing pc with
  | zero => simp [indexed, List.drop_eq_nil_of_le (show code.length ≤ pc by omega), run]
  | succ fuel ih =>
    by_cases h : pc < code.length
    · rw [List.drop_eq_getElem_cons h, run]
      simp only [indexed, List.getElem?_eq_getElem h, Option.bind_eq_bind, Option.bind]
      cases (if read s code[pc].arg then code[pc].yes else code[pc].no) with
      | stop b => simp [run]
      | skip n => simp only [ih (pc + 1 + n) (by omega), skip_drop s (code.drop (pc+1)) n, List.drop_drop]
    · simp [indexed, List.getElem?_eq_none (by omega : code.length ≤ pc),
            List.drop_eq_nil_of_le (by omega : code.length ≤ pc), run]

theorem indexed_compiler (s : Snapshot) (p : Expr) :
    indexed s (compile p (.stop true) (.stop false)) 0 (leaves p) =
    some (eval s p) := by
  rw [indexed_correct _ _ _ _ (by simp [linear_size]), List.drop_zero, compiler_correct]

end GateStudy.Policy
