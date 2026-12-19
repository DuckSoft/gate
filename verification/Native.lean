import Spec.IAP

/- A match on original policy and provider IDs. Forward authentication
   occupies an index but contributes no arm. The reader sees the snapshot
   of an already authenticated session, after its schema has been checked. -/
namespace GateStudy.Native
open GateStudy.Policy GateStudy.Spec.IAP

structure Row where
  provider : Nat
  binding : Binding

abbrev Table := List (Option Row)

structure Arm where
  id : Nat
  provider : Nat
  test : Condition Expr

def arms : Table → Nat → List Arm
  | [], _ => []
  | none :: rest, start => arms rest (start + 1)
  | some row :: rest, start =>
    ⟨start, row.provider, row.binding.resolved⟩ :: arms rest (start + 1)

def result (s : Snapshot) : Condition Expr → Bool
  | .loginOnly => true
  | .require p => eval s p

def run (id provider : Nat) (s : Snapshot) : List Arm → Bool
  | [] => false
  | a :: rest => if id = a.id ∧ provider = a.provider then result s a.test
                 else run id provider s rest

def lookup (table : Table) (id : Nat) := table[id]?.join

private theorem before {id start : Nat} (h : id < start) (provider : Nat) (s : Snapshot)
    (t : Table) : run id provider s (arms t start) = false := by
  induction t generalizing start with
  | nil => rfl
  | cons head rest ih =>
    cases head <;> simp [arms, run, Nat.ne_of_lt h, ih (Nat.lt_succ_of_lt h)]

private theorem at_index (id provider : Nat) (s : Snapshot) (t : Table) (start : Nat) :
    run (start + id) provider s (arms t start) =
      (lookup t id).any (fun r => provider == r.provider && result s r.binding.resolved) := by
  induction t generalizing start id with
  | nil => simp [arms, run, lookup]
  | cons head rest ih =>
    cases id with
    | zero =>
      cases head with
      | none => exact before (Nat.lt_succ_self _) _ _ _
      | some row =>
        simp [arms, run, lookup, before (Nat.lt_succ_self start)]
        by_cases eq : provider = row.provider <;> simp [eq]
    | succ i =>
      have step : start + (i + 1) = start + 1 + i := by omega
      cases head <;> simp [arms, run, step, show start + 1 + i ≠ start by omega,
        ih, lookup]

/-- Every ID, including gaps, wrong providers and out-of-range requests. -/
theorem dispatch_correct (id provider : Nat) (s : Snapshot) (t : Table) :
    run id provider s (arms t 0) =
      (lookup t id).any (fun r => provider == r.provider && result s r.binding.resolved) := by
  simpa using at_index id provider s t 0

theorem named_correct {id : Nat} {t : Table} {row : Row}
    (bound : lookup t id = some row) (s : Session) (same : s.schema = row.binding.client.schema) :
    run id row.provider s.slots (arms t 0) = allows row.binding s := by
  rw [dispatch_correct, bound]
  simp only [Option.any_some, beq_self_eq_true, Bool.true_and]
  have ok := row.binding.linked
  unfold allows
  cases hs : row.binding.source <;> rw [hs] at ok
  · simp [lower] at ok
    rw [← ok]
    rfl
  · rename_i x
    cases e : resolve row.binding.client x <;> simp [lower, e] at ok
    simp only [← ok, result, resolve_correct same e]

end GateStudy.Native
