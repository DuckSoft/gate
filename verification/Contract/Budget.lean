import Spec.Routing

/- The source language contains arbitrarily long exact keys. Before any
   table or native emission, Gate constructs a byte DFA with an EOF output
   and a finite state budget. Give a lower bound already on canonical paths.
   No assertion about a particular compiler's internal numbering is needed. -/
namespace GateStudy.Contract.Budget
open GateStudy.Spec.Path

/-- Two prefixes are distinguishable when the same suffix turns both into
    canonical paths with different output. This depends only on the source
    language. No generated states, tables or compilation results occur. -/
def Separate {β : Type} (observe : Bytes → β) (a b : Bytes) : Prop :=
  ∃ z, Canonical (a ++ z) ∧ Canonical (b ++ z) ∧ observe (a ++ z) ≠ observe (b ++ z)

def Fits {β : Type} (limit : Nat) (observe : Bytes → β) : Prop :=
  ∀ (k : Nat) (ps : Fin k → Bytes),
    (∀ i j, i ≠ j → Separate observe (ps i) (ps j)) → k ≤ limit

def stateLimit : Nat := 65536

/-- A necessary condition on the pre-optimization route DFA. The output
    observes the winning rule at EOF. Captures are a separate obligation. -/
structure DFA (states : Nat) (β : Type) where
  start : Fin states
  step : Fin states → UInt8 → Fin states
  output : Fin states → β

variable {states : Nat} {β : Type}

def endAt (m : DFA states β) (path : Bytes) := path.foldl m.step m.start

theorem necessary (m : DFA states β) (observe : Bytes → β)
    (ok : ∀ p, Canonical p → m.output (endAt m p) = observe p) :
    Fits states observe := by
  intro k ps separate
  let f : Fin k → Fin states := fun i => endAt m (ps i)
  have distinct (i j : Fin k) (ne : i ≠ j) (same : f i = f j) : False := by
    obtain ⟨z, left, right, diff⟩ := separate i j ne
    apply diff
    rw [← ok _ left, ← ok _ right]
    unfold endAt
    rw [List.foldl_append, List.foldl_append]
    exact congrArg (fun s => m.output (z.foldl m.step s)) same
  have unique : ((List.finRange k).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp (fun h => distinct _ _ h)
  have size := unique.length_le_of_subset (l₂ := List.finRange states)
    (fun _ _ => List.mem_finRange _)
  simpa using size

def key (n : Nat) : Bytes := 47 :: List.replicate n 97

private theorem scan_a (n : Nat) :
    scan (List.replicate n 97) = some (List.replicate n (.raw 97)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, scan.eq_def]
    simp [ih, List.replicate_succ, show (97 : UInt8) < 128 by decide]

theorem canonical_key (n : Nat) : Canonical (key n) := by
  have scanned : scan (key n) = some (.raw 47 :: List.replicate n (.raw 97)) := by
    unfold key
    rw [scan.eq_def]
    simp [scan_a, show (47 : UInt8) < 128 by decide]
  have valid : (.raw 47 :: List.replicate n (.raw 97) : List Token).all Token.valid := by
    apply List.all_eq_true.mpr
    intro x mem
    simp at mem
    rcases mem with rfl | ⟨_, rfl⟩ <;> decide
  have printed : (List.replicate n (Token.raw 97)).flatMap Token.print = List.replicate n 97 := by
    clear scanned valid
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih, Token.print]
  have well : shape (key n) := by
    have split := List.splitOn_eq_singleton (show (47 : UInt8) ∉ List.replicate n 97 by simp)
    have noDots : List.replicate n (97 : UInt8) ≠ [46] ∧
        List.replicate n (97 : UInt8) ≠ [46, 46] := by
      cases n <;> simp [List.replicate_succ]
    have noSlashes : (47,47) ∉ (key n).zip (key n).tail := by
      cases n with
      | zero => decide
      | succ n =>
        change (47,47) ∉ ((47 : UInt8) :: List.replicate (n+1) 97).zip (List.replicate (n+1) 97)
        rw [List.replicate_succ (n := n) (a := (97 : UInt8)), List.zip_cons_cons,
          ← List.replicate_succ, List.zip_replicate]
        simp
    simp only [shape, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨rfl, by simpa using noSlashes⟩, ?_⟩
    simp [key, split, noDots]
  unfold Canonical canon
  rw [scanned]
  simp only [Option.bind_eq_bind, Option.bind, valid, List.flatMap_cons, printed]
  change (if true && shape (key n) then some (key n) else none) = _
  simp [well]

/-- All prefixes /a^i for i ≤ n are distinguishable. Complete the first
    one to the exact path. Appending those same bytes to any other prefix
    gives a canonical path of a different length. -/
theorem exact_bound (observe : Bytes → β) (hit : β → Prop) (n : Nat)
    (ok : ∀ p, Canonical p → (hit (observe p) ↔ p = key n))
    (fits : Fits states observe) : n + 1 ≤ states := by
  apply fits (n+1) (fun i => key i.val)
  intro i j ne
  let k := n - i.val
  have append (r : Nat) : key r ++ List.replicate k 97 = key (r+k) := by
    simp [key, List.replicate_append_replicate]
  have full : i.val + k = n := by unfold k; omega
  refine ⟨List.replicate k 97, ?_⟩
  simp only [append, full]
  refine ⟨canonical_key _, canonical_key _, ?_⟩
  intro same
  have accepted := (ok (key n) (canonical_key n)).mpr rfl
  rw [same] at accepted
  have eq := congrArg List.length ((ok _ (canonical_key _)).mp accepted)
  simp [key] at eq
  omega

theorem exceeds_gate_limit (observe : Bytes → β) (hit : β → Prop)
    (ok : ∀ p, Canonical p → (hit (observe p) ↔ p = key stateLimit)) :
    ¬ Fits stateLimit observe := by
  intro fits
  exact Nat.not_succ_le_self _ (exact_bound observe hit _ ok fits)

open GateStudy.Spec.Routing

/-- A single exact location is enough. No assumption about the regex
    language, regular expression compiler or captures is needed. -/
theorem exact_location (s : String) (n : Nat) (spelling : literal s = key n)
    (rules : Rules 1) (one : rules 0 = ⟨.exact s, []⟩)
    (fits : Fits states (winner rules)) : n + 1 ≤ states := by
  refine exact_bound (winner rules) (· = some 0) n ?_ fits
  intro p _
  rw [winner_iff]
  have eq : eligible rules p 0 = true ↔ p = key n := by
    by_cases e : key n = p
    · simp [eligible, one, matchRule, spelling, e]
    · simp [eligible, one, matchRule, spelling, e, Ne.symm e]
  refine ⟨fun win => eq.mp win.1, fun h => ⟨eq.mpr h, ?_⟩⟩
  intro j _
  have zero : j = 0 := by omega
  rw [zero]
  exact Nat.le_refl _

end GateStudy.Contract.Budget
