import Tagged.WalkMap
import TDFA.Layout

open Aeneas Aeneas.Std Aeneas.Std.WP GateStudy.Loops GateStudy.TDFA.Ordered
open GateStudy.TDFA GateStudy.Spec

namespace GateStudy.SeedProof

variable {I : Type} {base width : Usize} {pending : Slice I}

abbrev Stack (I : Type) := WalkVec.Stack I moves.Source

def readStack (s : Stack I) :=
  (WalkModel.decode s).map (thread (List.map MovesProof.decode))

def indexed (base width : Nat) (xs : List I) :=
  xs.mapIdx (fun j pc => (pc,List.ofFn (old base j width)))

theorem layout (base width : Nat) (xs : List I) :
    indexed base width xs = (threads base width xs).map (thread List.ofFn) := by
  induction xs generalizing base with
  | nil => simp [indexed,threads]
  | cons q qs ih =>
    rw [threads,List.map_cons,← ih]
    simp only [indexed,List.mapIdx_cons,thread,List.cons.injEq,true_and]
    apply List.mapIdx_eq_mapIdx_iff.mpr
    intro j _
    have eq : old base (j+1) width = old (base+width) j width := by
      funext k
      simp [old,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    rw [eq]

theorem pending_stack {i : Usize} {xs ys : Stack I}
    (bound : base.val + pending.val.length * width.val ≤ Usize.max)
    (h : moves.seed.prepare_loop base width pending xs i = .ok ys) :
    readStack ys = indexed base.val width.val (pending.val.take i.val) ++ readStack xs := by
  rw [moves.seed.prepare_loop.eq_def] at h
  split at h
  · rename_i pos
    obtain ⟨j,sub,h⟩ := bind_inv h
    obtain ⟨q,read,h⟩ := bind_inv h
    obtain ⟨v,make,h⟩ := bind_inv h
    obtain ⟨s,put,h⟩ := bind_inv h
    have succ := WalkVec.previous pos sub
    have found := read_inv read
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    have room : base.val + j.val * width.val + width.val ≤ Usize.max := by
      have le := Nat.mul_le_mul_right width.val lt
      rw [Nat.succ_mul] at le
      omega
    have correct := SlotsProof.old_correct base j width room
    rw [make,spec_ok] at correct
    rw [pending_stack bound h,succ,List.take_add_one,found]
    simp [indexed,List.mapIdx_append,List.length_take, Nat.min_eq_left (Nat.le_of_lt lt),
      readStack,WalkModel.decode,WalkVec.contents,WalkVec.push put,thread,correct]
  · rename_i endLoop
    have zero : i.val = 0 := by simp at endLoop; omega
    simp at h
    subst ys
    simp [zero,indexed]
termination_by i.val
decreasing_by omega


def room (base width len : Nat) (saved : Bool) :=
  base + len * width + (if saved then width else 0) ≤ Usize.max

theorem prepare {ci : core.marker.Copy I} {saved : Bool} {entry : Option I}
    {out : moves.seed.Seed I}
    (fit : room base.val width.val pending.val.length saved)
    (h : moves.seed.prepare ci base width pending saved entry = .ok out) :
    readStack out.stack =
      (threads base.val width.val pending.val).map (thread List.ofFn) ++
        (if saved then [] else entry.toList.map (fun pc =>
          (pc,List.replicate width.val Source.unset))) ∧
    (out.fallback.map alloc.vec.Vec.val).map (List.map MovesProof.decode) =
      if saved then some (List.ofFn (old base.val pending.val.length width.val)) else none := by
  have bound : base.val + pending.val.length * width.val ≤ Usize.max := by
    unfold room at fit
    omega
  unfold moves.seed.prepare at h
  obtain ⟨s,init,h⟩ := bind_inv h
  obtain ⟨xs,loop,h⟩ := bind_inv h
  have ordered := pending_stack bound loop
  simp only [Slice.len_val,List.take_length,layout] at ordered
  cases saved with
  | true =>
    obtain ⟨v,make,h⟩ := bind_inv h
    have ok := SlotsProof.old_correct base pending.len width (by simpa [room] using fit)
    rw [make,spec_ok] at ok
    simp at init h
    subst s out
    rw [ordered]
    simp [ok,readStack,WalkModel.decode,WalkVec.contents,alloc.vec.Vec.new]
  | false =>
    simp at h
    subst out
    cases entry with
    | none =>
      simp at init
      subst s
      rw [ordered]
      simp [readStack,WalkModel.decode,WalkVec.contents,alloc.vec.Vec.new]
    | some pc =>
      obtain ⟨v,make,put⟩ := bind_inv init
      have ok := alloc.vec.from_elem_global_spec moves.Source.Insts.CoreCloneClone
        moves.Source.Unset width (by rfl)
      rw [make,spec_ok] at ok
      rw [ordered]
      simp [readStack,WalkModel.decode,WalkVec.contents,WalkVec.push put,ok.1,
        alloc.vec.Vec.new,thread,MovesProof.decode]


variable {r : Regex.Program} {w : Nat}

def initial (anchored start : Bool) (f : Frontier (PC r) (Sources w)) :=
  if !f.saved.isSome && (start || !anchored) then
    f.pending ++ [(r.entry,fun _ => Source.unset)]
  else f.pending

structure Input (r : Regex.Program) {w : Nat} (ci : core.marker.Copy (PC r))
    (anchored start : Bool) (f : Frontier (PC r) (Sources w))
    (seed : moves.seed.Seed (PC r)) where
  base : Usize
  width : Usize
  size : width.val = w
  pending : Slice (PC r)
  saved : Bool
  source : f = load base.val w ⟨pending.val,saved⟩
  fit : room base.val width.val pending.val.length saved
  run : moves.seed.prepare ci base width pending saved
    (if start || !anchored then some r.entry else none) = .ok seed

theorem Input.correct {ci : core.marker.Copy (PC r)} {anchored start : Bool}
    {f : Frontier (PC r) (Sources w)} {seed : moves.seed.Seed (PC r)}
    (a : Input r ci anchored start f seed) :
    readStack seed.stack = (initial anchored start f).map (thread List.ofFn) ∧
    (seed.fallback.map alloc.vec.Vec.val).map (List.map MovesProof.decode) =
      f.saved.map List.ofFn := by
  obtain ⟨base,width,rfl,pending,saved,rfl,fit,run⟩ := a
  have ok := prepare fit run
  cases saved <;> cases e : start || !anchored <;>
    simpa [initial,load,e,thread,List.ofFn_const] using ok

#print axioms GateStudy.SeedProof.Input.correct
end GateStudy.SeedProof
