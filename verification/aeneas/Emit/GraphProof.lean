import Plain.StateProof
import Tagged.MovesProof
open Aeneas Aeneas.Std GateStudy.Loops GateStudy.TDFA
namespace GateStudy.GraphProof
open moves.graph

private theorem guard {p : Prop} [Decidable p] {x : Unit} (h : massert p = .ok x) : p := by
  by_cases hp : p
  · exact hp
  · simp [massert,hp] at h

private theorem operands (op : Slice moves.Source) (n i : Usize) (xs : List moves.Source)
    (tail : op.val.drop i.val = xs) (run : validate_loop op n i = .ok ()) :
    (xs.map MovesProof.decode).all (fits n.val) = true := by
  induction xs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [validate_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok] at run
    obtain ⟨_,check,run⟩ := bind_inv run
    simp only [inc,bind_ok] at run
    rw [List.map_cons,List.all_cons,ih k rest run,Bool.and_true]
    cases v with
    | Old slot =>
      obtain ⟨_,bound,_⟩ := bind_inv check
      simpa [MovesProof.decode,fits] using guard bound
    | _ => rfl

theorem checked {op : Slice moves.Source} {n expected : Usize}
    (run : validate op n expected = .ok ()) :
    op.val.length = expected.val ∧
    (op.val.map MovesProof.decode).all (fits n.val) = true := by
  unfold validate at run
  obtain ⟨_,bound,ok⟩ := bind_inv run
  exact ⟨by simpa using congrArg UScalar.val (guard bound),operands op n 0#usize _ (by simp) ok⟩


variable {T U : Type}
abbrev Lookup (T : Type) := core.ops.function.Fn T Usize (Slice moves.Source)
abbrev Arity (U : Type) := core.ops.function.Fn U U32 Usize

abbrev Pool := Usize → List moves.Source

def expand (ops : Pool) (e : moves.graph.Edge) : TDFA.Edge :=
  ⟨e.to.val,(ops e.op).map MovesProof.decode⟩

def translate (ops : Pool) (r : moves.graph.Row) : TDFA.Row :=
  ⟨r.count.val,r.finish.winner.map UScalar.val,(alloc.vec.Vec.deref r.finish.values).val.map MovesProof.decode,
    (r.edges.val.map (expand ops)).toArray⟩

def machine (ops : Pool) (rows : Slice moves.graph.Row) : Machine :=
  (rows.val.map (translate ops)).toArray

variable {ops : Pool} {rows : Slice moves.graph.Row}

private theorem width_ok : WIDTH = .ok 94#usize := by
  simp [WIDTH,FIRST,UScalar.cast,lift]
  have large := (126#usize).bv.isLt
  change (126#usize).val < 2 ^ System.Platform.numBits at large
  simp at large
  have eq (n : Nat) (x : Usize) (same : x.val = n) :
      ((BitVec.ofNat System.Platform.numBits n)#uscalar : Usize) = x := by
    apply UScalar.eq_of_val_eq
    change (BitVec.ofNat System.Platform.numBits n).toNat = x.val
    subst n
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt x.bv.isLt
  have cast₁ : (126#System.Platform.numBits#uscalar : Usize) = 126#usize := by exact eq _ _ (by simp)
  have cast₂ : (33#System.Platform.numBits#uscalar : Usize) = 33#usize := by exact eq _ _ (by simp)
  rw [cast₁,cast₂]
  have sub : (126#usize - 33#usize : Result Usize) = .ok 93#usize := by
    change UScalar.sub _ _ = _
    unfold UScalar.sub
    simp; exact eq _ _ (by simp)
  change (Aeneas.Std.bind (126#usize - 33#usize : Result Usize) (fun i => i + 1#usize)) = _
  rw [sub,bind_ok]
  change UScalar.add _ _ = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp [show 94 < 2 ^ System.Platform.numBits by omega]

private theorem step {a : Aeneas.Std.Array moves.graph.Edge 94#usize}
    {k : Usize} {e : moves.graph.Edge} (h : a.val[k.val]? = some e) :
    a.index_usize k = .ok e := by
  unfold Aeneas.Std.Array.index_usize
  split <;> simp_all

def good (g : Machine) (count : Nat) (e : TDFA.Edge) : Bool :=
  e.target < g.size && e.moves.length == (row g e.target).count && e.moves.all (fits count)

private theorem edge_ok {count : Usize} {e : moves.graph.Edge} {op : Slice moves.Source}
    {dest : moves.graph.Row} (found : ops e.op = op.val)
    (atDest : Slice.index_usize rows e.to = .ok dest)
    (ok : validate op count dest.count = .ok ()) :
    good (machine ops rows) count.val (expand ops e) := by
  obtain ⟨length,all⟩ := checked ok
  have h := read_inv atDest
  have lt := List.getElem?_eq_some_iff.mp h
  obtain ⟨inside,rfl⟩ := lt
  simp [good,machine,expand,found,inside,row,translate,length,all]

variable {reader : Lookup T} {pool : T}

def Programs (reader : Lookup T) (pool : T) (ops : Pool) : Prop :=
  ∀ id op, reader.call pool id = .ok op → ops id = op.val

private theorem edges (lookup : Programs reader pool ops) (count : Usize)
    (a : Aeneas.Std.Array moves.graph.Edge 94#usize) (k : Usize) (xs : List moves.graph.Edge)
    (tail : a.val.drop k.val = xs)
    (run : check_loop0_loop0 reader rows pool count a k = .ok ()) :
    (xs.map (expand ops)).all (good (machine ops rows) count.val) := by
  induction xs generalizing k with
  | nil => rfl
  | cons e es ih =>
    have size : a.val.length = 94 := by simp
    have len := congrArg List.length tail
    simp only [List.length_drop,List.length_cons,size] at len
    have inside : k < 94#usize := by simp; omega
    have cell := step (a := a) (k := k) (e := e) (by simpa using congrArg List.head? tail)
    rw [check_loop0_loop0.eq_def] at run
    simp only [width_ok,bind_ok,ite_eq_left inside,cell] at run
    obtain ⟨op,found,run⟩ := bind_inv run
    obtain ⟨dest,atDest,run⟩ := bind_inv run
    obtain ⟨⟨⟩,ok,run⟩ := bind_inv run
    obtain ⟨j,inc,rest⟩ := bind_inv run
    have later : a.val.drop j.val = es := by rw [next_inv inc,← List.drop_drop,tail];rfl
    rw [List.map_cons,List.all_cons,edge_ok (lookup _ _ found) atDest ok,ih j later rest]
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

private theorem finish (lookup : Plans arity plans groups) {r : moves.graph.Row} {n k : Usize}
    (read : (match r.finish.winner with
      | none => Result.ok 0#usize
      | some id => arity.call plans id) = .ok n)
    (mul : (2#usize * n : Result Usize) = .ok k)
    (ok : validate (alloc.vec.Vec.deref r.finish.values) r.count k = .ok ())
    (later : (r.edges.val.map (expand ops)).all (good (machine ops rows) r.count.val)) :
    validRow groups (machine ops rows) (translate ops r) := by
  obtain ⟨len,all⟩ := checked ok
  change (alloc.vec.Vec.deref r.finish.values).val.length = k.val at len
  rw [StateProof.mul mul] at len
  change ((alloc.vec.Vec.deref r.finish.values).val.map MovesProof.decode).all (fits r.count.val) = true at all
  cases h : r.finish.winner with
  | none =>
    rw [h] at read
    simp at read
    subst n
    simp at len
    simp [validRow,translate,h,width,later,len]
  | some id =>
    rw [h] at read
    simp [validRow,translate,h,lookup _ _ read,len,all,width,later]

private theorem each (lookup : Programs reader pool ops) (sizes : Plans arity plans groups)
    (i : Usize) (xs : List moves.graph.Row) (tail : rows.val.drop i.val = xs)
    (run : check_loop0 reader arity rows pool plans i = .ok ()) :
    (xs.map (translate ops)).all (validRow groups (machine ops rows)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨lt,cell,j,inc,rest⟩ := slice_step tail
    rw [check_loop0.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok] at run
    obtain ⟨n,read,run⟩ := bind_inv run
    obtain ⟨k,mul,run⟩ := bind_inv run
    obtain ⟨⟨⟩,ok,run⟩ := bind_inv run
    obtain ⟨⟨⟩,es,run⟩ := bind_inv run
    simp only [inc,bind_ok] at run
    have later := edges lookup _ _ _ r.edges.val (by simp) es
    rw [List.map_cons,List.all_cons,finish (r := r) sizes read mul ok later,ih j rest run]
    rfl

theorem validated (lookup : Programs reader pool ops) (sizes : Plans arity plans groups)
    (run : check reader arity rows pool plans = .ok ()) :
    wellFormed groups (machine ops rows) = true := by
  unfold check at run
  obtain ⟨r,atZero,run⟩ := bind_inv run
  obtain ⟨⟨⟩,_,run⟩ := bind_inv run
  have all := each lookup sizes _ rows.val (by simp) run
  have nonempty : rows.val ≠ [] := by
    intro empty
    have h := read_inv atZero
    rw [empty] at h
    contradiction
  rw [wellFormed,Bool.and_eq_true]
  refine ⟨by simp [machine,nonempty],?_⟩
  change (machine ops rows).all (validRow groups (machine ops rows)) = true
  simpa [machine] using all

/-- The row and program views refer to the same optimized graph the
    emitter receives. No hypothesis about the graph's validity is needed. -/
inductive Check : Machine → Prop where
  | passed {T U : Type} {reader : Lookup T} {pool : T} {ops : Pool}
      {arity : Arity U} {plans : U} {groups : _root_.Array Nat} {rows : Slice moves.graph.Row}
      (lookup : Programs reader pool ops) (sizes : Plans arity plans groups)
      (run : check reader arity rows pool plans = .ok ()) : Check (machine ops rows)

theorem Check.valid {g : Machine} (h : Check g) : ∃ groups, wellFormed groups g := by
  cases h with
  | passed lookup sizes run => exact ⟨_,validated lookup sizes run⟩

end GateStudy.GraphProof
#print axioms GateStudy.GraphProof.checked
#print axioms GateStudy.GraphProof.validated
#print axioms GateStudy.GraphProof.Check.valid
