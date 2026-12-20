import Tagged.GraphModel
open Aeneas Aeneas.Std GateStudy.Loops GateStudy.TDFA GateStudy.GraphModel
namespace GateStudy.GraphProof
open moves.graph

private theorem mul_val {x y z : Usize} (h : (x * y : Result Usize) = .ok z) :
    z.val = x.val * y.val := by
  change UScalar.mul x y = Result.ok z at h
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst z; simp

private theorem operands (op : Slice moves.Source) (n i : Usize) (xs : List moves.Source)
    (tail : op.val.drop i.val = xs) (run : validate_loop op n i = .ok true) :
    (xs.map MovesProof.decode).all (fits n.val) = true := by
  induction xs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨lt, cell, k, inc, rest⟩ := slice_step tail
    rw [validate_loop.eq_def] at run
    simp only [ite_eq_left lt, cell, bind_ok] at run
    cases v with
    | Old slot =>
      dsimp only at run
      split at run
      · simp at run
      rename_i hge
      simp only [inc, bind_ok] at run
      have hlt : slot.val < n.val := by simp at hge; omega
      rw [List.map_cons, List.all_cons, ih k rest run, Bool.and_true]
      simpa [MovesProof.decode, fits] using hlt
    | Unset | Boundary =>
      simp only [inc, bind_ok] at run
      rw [List.map_cons, List.all_cons, ih k rest run, Bool.and_true]
      rfl

theorem checked {op : Slice moves.Source} {n expected : Usize}
    (run : validate op n expected = .ok true) :
    op.val.length = expected.val ∧
    (op.val.map MovesProof.decode).all (fits n.val) = true := by
  unfold validate at run
  dsimp only at run
  split at run
  · simp at run
  rename_i eq
  simp at eq
  exact ⟨by simpa using eq, operands op n 0#usize _ (by simp) run⟩


variable {T U : Type}
abbrev Arity (U : Type) := core.ops.function.Fn U U32 Usize
export GateStudy.GraphModel (Lookup Pool expand translate machine Programs)

variable {ops : Pool} {rows : Slice moves.graph.Row}

def good (g : Machine) (count : Nat) (e : TDFA.Edge) : Bool :=
  e.target < g.size && e.moves.length == (row g e.target).count && e.moves.all (fits count)

private theorem edge_ok {count : Usize} {e : moves.graph.Edge} {op : Slice moves.Source}
    {dest : moves.graph.Row} (found : ops e.op = op.val)
    (atDest : Slice.index_usize rows e.to = .ok dest)
    (ok : validate op count dest.count = .ok true) :
    good (machine ops rows) count.val (expand ops e) := by
  obtain ⟨length, all⟩ := checked ok
  have h := read_inv atDest
  have lt := List.getElem?_eq_some_iff.mp h
  obtain ⟨inside, rfl⟩ := lt
  simp [good, machine, expand, found, inside, row, translate, length, all]

variable {reader : Lookup T} {pool : T}

private theorem edges (lookup : Programs reader pool ops) (r : moves.graph.Row)
    (k : Usize) (xs : List moves.graph.Edge)
    (tail : r.edges.val.drop k.val = xs)
    (run : check_edges_loop reader rows r pool k = .ok true) :
    (xs.map (expand ops)).all (good (machine ops rows) r.count.val) := by
  induction xs generalizing k with
  | nil => rfl
  | cons e es ih =>
    have size : r.edges.val.length = 94 := by simp
    have len := congrArg List.length tail
    simp only [List.length_drop, List.length_cons, size] at len
    have inside : k < 94#usize := by simp; omega
    have cell := array_step (a := r.edges) (k := k) (e := e) (by simpa using congrArg List.head? tail)
    rw [check_edges_loop.eq_def] at run
    simp only [width_ok, bind_ok, ite_eq_left inside, cell] at run
    split at run
    · simp at run
    obtain ⟨op, found, run⟩ := bind_inv run
    obtain ⟨dest, atDest, run⟩ := bind_inv run
    obtain ⟨ok, hval, run⟩ := bind_inv run
    cases ok with
    | false => simp at run
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨j, inc, rest⟩ := bind_inv run
      have later : r.edges.val.drop j.val = es := by rw [next_inv inc, ← List.drop_drop, tail]; rfl
      rw [List.map_cons, List.all_cons, edge_ok (lookup _ _ found) atDest hval, ih j later rest]
      rfl

variable {arity : Arity U} {plans : U} {groups : _root_.Array Nat}

def Plans (arity : Arity U) (plans : U) (groups : _root_.Array Nat) : Prop :=
  ∀ id n, arity.call plans id = .ok n → groups[id.val]? = some n.val

def validRow (groups : _root_.Array Nat) (g : Machine) (r : TDFA.Row) : Bool :=
  let arity := match r.winner with
    | none => r.values.isEmpty
    | some id => groups[id]?.any (fun n => r.values.length == 2 * n)
  arity && r.values.all (fits r.count) &&
    (r.edges.isEmpty || r.edges.size == width) && r.edges.all (good g r.count)

private theorem finish (lookup : Plans arity plans groups) {r : moves.graph.Row} {o : Option U32}
    {n k : Usize}
    (read : (match r.finish.winner with
      | none => Result.ok (none, 0#usize)
      | some id => do
          let n1 ← arity.call plans id
          Result.ok (r.finish.winner, n1)) = .ok (o, n))
    (mul : (2#usize * n : Result Usize) = .ok k)
    (ok : validate (alloc.vec.Vec.deref r.finish.values) r.count k = .ok true)
    (later : (r.edges.val.map (expand ops)).all (good (machine ops rows) r.count.val)) :
    validRow groups (machine ops rows) (translate ops r) := by
  obtain ⟨len, all⟩ := checked ok
  change (alloc.vec.Vec.deref r.finish.values).val.length = k.val at len
  rw [mul_val mul] at len
  change ((alloc.vec.Vec.deref r.finish.values).val.map MovesProof.decode).all (fits r.count.val) = true at all
  cases h : r.finish.winner with
  | none =>
    rw [h] at read
    simp at read
    obtain ⟨_, rfl⟩ := read
    simp at len
    simp [validRow, translate, h, width, later, len]
  | some id =>
    rw [h] at read
    obtain ⟨n1, hcall, hret⟩ := bind_inv read
    simp at hret
    obtain ⟨_, rfl⟩ := hret
    simp [validRow, translate, h, lookup _ _ hcall, len, all, width, later]

private theorem each (lookup : Programs reader pool ops) (sizes : Plans arity plans groups)
    (i : Usize) (xs : List moves.graph.Row) (tail : rows.val.drop i.val = xs)
    (run : check_rows_loop reader arity rows pool plans i = .ok true) :
    (xs.map (translate ops)).all (validRow groups (machine ops rows)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨lt, cell, j, inc, rest⟩ := slice_step tail
    rw [check_rows_loop.eq_def] at run
    simp only [ite_eq_left lt, cell, bind_ok] at run
    obtain ⟨⟨o, n⟩, read, run⟩ := bind_inv run
    obtain ⟨half, _, run⟩ := bind_inv run
    split at run
    · simp at run
    obtain ⟨k, mul, run⟩ := bind_inv run
    obtain ⟨b, ok, run⟩ := bind_inv run
    cases b with
    | false => simp at run
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨b1, es, run⟩ := bind_inv run
      cases b1 with
      | false => simp at run
      | true =>
        simp only [↓reduceIte, inc, bind_ok] at run
        have later := edges lookup { r with finish := { r.finish with winner := o } }
          0#usize r.edges.val (by simp) es
        rw [List.map_cons, List.all_cons, finish (r := r) sizes read mul ok later, ih j rest run]
        rfl

theorem validated (lookup : Programs reader pool ops) (sizes : Plans arity plans groups)
    (run : check reader arity rows pool plans = .ok true) :
    wellFormed groups (machine ops rows) = true := by
  unfold check at run
  obtain ⟨empty, hempty, run⟩ := bind_inv run
  cases empty with
  | true => simp at run
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨r, atZero, run⟩ := bind_inv run
    split at run
    · simp at run
    have all := each lookup sizes 0#usize rows.val (by simp) run
    have nonempty : rows.val ≠ [] := by
      intro e
      have h := read_inv atZero
      rw [e] at h
      contradiction
    rw [wellFormed, Bool.and_eq_true]
    refine ⟨by simp [machine, nonempty], ?_⟩
    change (machine ops rows).all (validRow groups (machine ops rows)) = true
    simpa [machine] using all

/-- The row and program views refer to the same optimized graph the
    emitter receives. No hypothesis about the graph's validity is needed. -/
inductive Check : Machine → Prop where
  | passed {T U : Type} {reader : Lookup T} {pool : T} {ops : Pool}
      {arity : Arity U} {plans : U} {groups : _root_.Array Nat} {rows : Slice moves.graph.Row}
      (lookup : Programs reader pool ops) (sizes : Plans arity plans groups)
      (run : check reader arity rows pool plans = .ok true) : Check (machine ops rows)

theorem Check.valid {g : Machine} (h : Check g) : ∃ groups, wellFormed groups g := by
  cases h with
  | passed lookup sizes run => exact ⟨_, validated lookup sizes run⟩

end GateStudy.GraphProof
#print axioms GateStudy.GraphProof.checked
#print axioms GateStudy.GraphProof.validated
#print axioms GateStudy.GraphProof.Check.valid
