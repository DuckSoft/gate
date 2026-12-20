import Plain.RowCells

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.PlainArrayProof
open GateStudy.TargetProof GateStudy.RowCells GateStudy.WalkVec GateStudy.ColumnsProof
namespace GateStudy.ColumnProof

variable {rows : States} {ids : Words} {b i : Usize} {out result : Vec Usize}

private theorem scan (small : b.val < 128) (xs : List Usize)
    (tail : ids.val.drop i.val = xs)
    (run : state.signature_loop rows ids b out i = .ok result) :
    result.val = out.val ++ signature xs (dest rows) (byte b) := by
  induction xs generalizing i out with
  | nil =>
    have done : ¬ i < ids.len := by simpa using tail
    rw [state.signature_loop.eq_def] at run
    simp [done] at run
    subst out; simp [signature]
  | cons q xs ih =>
    obtain ⟨lt,at_i,j,inc,rest⟩ := slice_step tail
    rw [state.signature_loop.eq_def] at run
    simp only [ite_eq_left lt,at_i,bind_ok,inc] at run
    obtain ⟨row,read,run⟩ := bind_inv run
    obtain ⟨t,next,run⟩ := bind_inv run
    obtain ⟨mid,write,run⟩ := bind_inv run
    have val : (byte b).toNat = b.val := by
      simp [byte,Nat.mod_eq_of_lt (show b.val < 256 by omega)]
    have eq : dest rows q (byte b) = t := by
      simp [dest,read_inv read,val,StateProof.read next]
    rw [ih rest run,push write]
    simp [signature,eq]

theorem column (small : b.val < 128) (run : state.signature rows ids b = .ok result) :
    result.val = signature ids.val (dest rows) (byte b) := by
  have h := scan (ids := ids) (rows := rows) (i := 0#usize)
    (out := alloc.vec.Vec.with_capacity Usize ids.len) small ids.val (by simp) run
  change result.val = [] ++ signature ids.val (dest rows) (byte b) at h
  exact h

abbrev Key := List Usize
abbrev Map := Key → Option Usize

/-- The standard map adapter for entry(column).or_insert(next). -/
def intern : core.ops.function.FnMut Map (Vec Usize × Usize) Usize where
  FnOnceInst := ⟨fun d p => .ok ((d p.1.val).getD p.2)⟩
  call_mut d p :=
    let x := (d p.1.val).getD p.2
    .ok (x, fun y => if y = p.1.val then some x else d y)

def Valid (d : Map) (keys : List Key) : Prop :=
  ∀ k, (d k).map UScalar.val = if k ∈ keys then some (keys.idxOf k) else none

variable {d : Map} {keys : List Key} {key : Key}
theorem lookup (valid : Valid d keys) (next : Usize) (size : next.val = keys.length) :
    ((d key).getD next).val = keys.idxOf key := by
  have get := valid key
  cases h : d key <;> by_cases mem : key ∈ keys <;>
    simp_all


def record (d : Map) (k : Key) (x : Usize) : Map :=
  fun y => if y = k then some x else d y

theorem extend (valid : Valid d keys) {x : Usize} (pos : x.val = keys.idxOf key) :
    Valid (record d key x) (if key ∈ keys then keys else keys ++ [key]) := by
  intro y
  unfold record
  by_cases eq : y = key
  · subst y
    by_cases mem : key ∈ keys
    · simp [pos,mem]
    · simp [pos,mem,List.idxOf_append]
  · simp only [ite_eq_right eq,valid y]
    by_cases mem : key ∈ keys
    · simp [mem]
    by_cases present : y ∈ keys
    · simp [mem,present,List.idxOf_append_of_mem present]
    · simp [mem,present,eq]


def keyOf (rows : States) (ids : Words) := signature ids.val (dest rows)

theorem step (f : UInt8 → Key) (x : UInt8) {reps next : Vec Usize}
    (mem : Valid d ((reps.val.map byte).map f))
    (slot : i.val = ((reps.val.map byte).map f).idxOf (f x))
    (current : byte b = x)
    (run : (if i = alloc.vec.Vec.len reps then alloc.vec.Vec.push reps b
      else Result.ok reps) = .ok next) :
    next.val.map byte = GateStudy.ColumnsProof.insert f (reps.val.map byte) x ∧
    Valid (record d (f x) i) ((next.val.map byte).map f) ∧
    ∀ u ∈ next.val, u = b ∨ u ∈ reps.val := by
  have grown := extend mem slot
  have len : (alloc.vec.Vec.len reps).val = reps.val.length := by simp [alloc.vec.Vec.val]
  by_cases h : f x ∈ (reps.val.map byte).map f
  · have lt := List.idxOf_lt_length_iff.mpr h
    rw [← slot,List.length_map,List.length_map,← len] at lt
    have ne : i ≠ alloc.vec.Vec.len reps := by intro e; rw [e] at lt;omega
    rw [ite_eq_right ne] at run
    have eq : reps = next := by simpa using run
    subst next
    exact ⟨by simp only [GateStudy.ColumnsProof.insert,ite_eq_left h],by simpa only [ite_eq_left h] using grown,fun _ m => .inr m⟩
  · have eq : i = alloc.vec.Vec.len reps := by
      apply UScalar.eq_of_val_eq
      rw [slot,List.idxOf_eq_length h,len,List.length_map,List.length_map]
    rw [ite_eq_left eq] at run
    rw [push run]
    rw [ite_eq_right h] at grown
    refine ⟨?_,?_,?_⟩
    · simp only [GateStudy.ColumnsProof.insert,ite_eq_right h,List.map_append,List.map_singleton,current]
    · simpa [current] using grown
    · simp;grind

end GateStudy.ColumnProof
