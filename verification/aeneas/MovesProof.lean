import Moves
import TDFA.Machine

open Aeneas Aeneas.Std Aeneas.Std.WP
open GateStudy.TDFA

namespace GateStudy.MovesProof

def decode : moves.Source → Source
  | .Unset => .unset
  | .Old i => .old i.val
  | .Boundary => .boundary

abbrev Writes := List (Nat × Source)

/-- Observe exactly the assignments the host compiler passes to the
    tuple writer, in call order. -/
def traceWrites : core.ops.function.FnMut Writes (Usize × moves.Source) Unit where
  FnOnceInst := ⟨fun _ _ => .ok ()⟩
  call_mut w p := .ok ((), w ++ [(p.1.val, decode p.2)])

def sparse (j : Nat) : List Source → Writes
  | [] => []
  | v :: vs =>
    (if v = .old j then [] else [(j, v)]) ++ sparse (j+1) vs

/-- Interpret each successful callback by how it extends the ordered
    assignment list. This works both for traces and real tuple fragments. -/
theorem loop_correct {Y : Type}
    (sink : core.ops.function.FnMut Y (Usize × moves.Source) Unit)
    (emit : Writes → Y)
    (law : ∀ out i v, sink.call_mut (emit out) (i,v) =
      .ok ((),emit (out ++ [(i.val,decode v)])))
    (op : Slice moves.Source) (out : Writes) (i : Usize)
    (xs : List moves.Source) (rest : op.val.drop i.val = xs) :
    spec (moves.lower_loop sink op (emit out) i) fun result =>
      result = emit (out ++ sparse i.val (xs.map decode)) := by
  induction xs generalizing i out with
  | nil =>
    have stop : ¬ i < op.len := by simpa using rest
    rw [moves.lower_loop.eq_def]
    simp [stop, sparse]
  | cons x xs ih =>
    have length := congrArg List.length rest
    simp only [List.length_drop, List.length_cons] at length
    have inside : i < op.len := by simp; omega
    have room : i.val + (1#usize).val ≤ Usize.max := by
      have cap := op.length_ineq
      simp
      omega
    have at_i : op.val[i.val]? = some x := by
      have head := congrArg List.head? rest
      simpa using head
    rw [moves.lower_loop.eq_def]
    dsimp only
    rw [ite_eq_left inside]
    apply spec_bind (Pₘ := fun t => t = x)
    · unfold Slice.index_usize
      simp [at_i]
    intro t same
    subst t
    apply spec_bind (Pₘ := fun b => b = decide (decode x = .old i.val))
    · cases x with
      | Old j =>
        by_cases eq : j = i
        · simp [eq, decode]
        · have diff : j.val ≠ i.val := fun h => eq (by scalar_tac)
          simp [eq, diff, decode]
      | _ => simp [decode]
    rintro b rfl
    apply spec_bind (Pₘ := fun w => w = emit (out ++
      (if decode x = .old i.val then [] else [(i.val, decode x)])))
    · by_cases same : decode x = .old i.val <;> simp [same, law]
    rintro w rfl
    apply spec_bind (Usize.add_spec room)
    intro j next
    have eq : j.val = i.val + 1 := by simpa using next
    have remnant : op.val.drop j.val = xs := by
      rw [eq, ← List.drop_drop, rest]
      rfl
    apply spec_mono (ih (out ++ (if decode x = .old i.val then [] else [(i.val,decode x)])) j remnant)
    rintro result rfl
    simp [sparse, eq]

/-- Lookup in a parallel assignment. All reads refer to the same old bank. -/
def value : Writes → Nat → Source
  | [], i => .old i
  | (j, v) :: rest, i => if j = i then v else value rest i

def execute (w : Writes) (old : Bank) (pos : Nat) : Bank :=
  fun i => read old pos (value w i)

private theorem before (xs : List Source) (i j : Nat) (lt : i < j) :
    value (sparse j xs) i = .old i := by
  induction xs generalizing j with
  | nil => rfl
  | cons v xs ih =>
    rw [sparse]
    split <;> simp [value, ih (j+1) (by omega), show j ≠ i by omega]

private theorem at_cell (xs : List Source) (i j : Nat) :
    value (sparse j xs) (j+i) = xs[i]?.getD (.old (j+i)) := by
  induction xs generalizing i j with
  | nil => simp [sparse, value]
  | cons v xs ih =>
    rw [sparse]
    cases i with
    | zero =>
      by_cases same : v = .old j
      · simp [same, before xs j (j+1) (by omega)]
      · simp [same, value]
    | succ i =>
      have eq : j + (i+1) = (j+1)+i := by omega
      have ne : j ≠ (j+1)+i := by omega
      split <;> simp [value, eq, ne, ih i (j+1)]

private theorem destinations (xs : List Source) (j : Nat) :
    (sparse j xs).Pairwise (fun a b => a.1 < b.1) ∧
    ∀ a ∈ sparse j xs, j ≤ a.1 ∧ a.1 < j + xs.length := by
  induction xs generalizing j with
  | nil => simp [sparse]
  | cons v xs ih =>
    obtain ⟨ordered, bounds⟩ := ih (j+1)
    rw [sparse]
    have rest : ∀ p ∈ sparse (j+1) xs, j ≤ p.1 ∧ p.1 < j + (v::xs).length := by
      intro p mem
      have h := bounds p mem
      simp only [List.length_cons]
      omega
    split
    · exact ⟨ordered, rest⟩
    · constructor
      · exact List.pairwise_cons.mpr ⟨fun a h => (bounds a h).1, ordered⟩
      · intro a mem
        rcases List.mem_cons.mp mem with rfl | h
        · simp
        · exact rest a h

/-- For every possible Rust move list, the compiler loop terminates.
    The generated tuple has no duplicate destinations, and executing it
    agrees with all simultaneous moves, even for cycles and swaps. -/
theorem lower_correct (op : Slice moves.Source) :
    spec (moves.lower traceWrites op []) fun w =>
      w.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ a ∈ w, a.1 < op.val.length) ∧
      ∀ (target pos : Nat) (old : Bank),
        execute w old pos = transfer ⟨target, op.val.map decode⟩ old pos := by
  apply spec_mono (loop_correct traceWrites id (by intros; rfl) op [] 0#usize op.val (by simp))
  rintro w rfl
  simp only [List.nil_append]
  obtain ⟨ordered, bounds⟩ := destinations (op.val.map decode) 0
  refine ⟨ordered, fun a h => ?_, ?_⟩
  · simpa using (bounds a h).2
  · intro target pos old
    funext i
    have eq := at_cell (op.val.map decode) i 0
    simp only [Nat.zero_add] at eq
    exact congrArg (read old pos) eq

/-- The production bank has at most 256 slots. This structural condition
    is independent of the emitter and of the values stored in the bank. -/
def Bounded (g : Machine) : Prop :=
  ∀ q k, let xs := (edge g q k).moves
         xs.length ≤ 256 ∧ ∀ x ∈ xs, fits 256 x

def encode : (x : Source) → fits 256 x → moves.Source
  | .unset, _ => .Unset
  | .boundary, _ => .Boundary
  | .old j, h => .Old (Usize.ofNat j (by
    have lt : j < 256 := of_decide_eq_true h
    exact Nat.le_trans (Nat.le_of_lt lt) (by decide)))

private theorem decode_encode (x : Source) (h : fits 256 x) : decode (encode x h) = x := by
  cases x <;> rfl

def operands (g : Machine) (bound : Bounded g) (q k : Nat) : Slice moves.Source :=
  Slice.from ((edge g q k).moves.attach.map (fun x => encode x.val ((bound q k).2 _ x.property)))
    (by simpa using (Nat.le_trans (bound q k).1 (show 256 ≤ Usize.max by scalar_tac)))

private theorem operands_correct (g : Machine) (bound : Bounded g) (q k : Nat) :
    (operands g bound q k).val.map decode = (edge g q k).moves := by
  simp [operands, Function.comp_def, decode_encode]

/-- A program associates each control edge with its tuple. The input
    graph continues to supply control flow and EOF output unchanged. -/
abbrev Program := Nat → Nat → Result Writes

def compile (g : Machine) (bound : Bounded g) : Program :=
  fun q k => moves.lower traceWrites (operands g bound q k) []

def runFrom (g : Machine) (code : Program) (q : Nat) (old : Bank) (pos : Nat) :
    Spec.Path.Bytes → Result Output
  | [] => .ok (finish (row g q) old pos)
  | b :: bs => do
    let k := b.toNat - 33
    let writes ← code q k
    runFrom g code (edge g q k).target (execute writes old pos) (pos+1) bs

/-- All machines, starting states, banks, positions and finite input paths.
    No certificate, graph comparison, or instance of a test site is used. -/
theorem every_path (g : Machine) (bound : Bounded g) (q : Nat) (old : Bank)
    (pos : Nat) (path : Spec.Path.Bytes) :
    spec (runFrom g (compile g bound) q old pos path) fun result =>
      result = TDFA.runFrom g q old pos path := by
  induction path generalizing q old pos with
  | nil => simp [runFrom, TDFA.runFrom]
  | cons b bs ih =>
    let k := b.toNat - 33
    rw [runFrom, TDFA.runFrom]
    apply spec_bind (lower_correct (operands g bound q k))
    rintro w ⟨_, _, same⟩
    have step := same (edge g q k).target pos old
    rw [operands_correct] at step
    rw [step]
    exact ih _ _ _

#print axioms lower_correct
#print axioms every_path
end GateStudy.MovesProof
