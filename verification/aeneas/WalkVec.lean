import Walk.Funs
import Loops

open Aeneas Aeneas.Std Aeneas.Std.WP GateStudy.Loops
namespace GateStudy.WalkVec

abbrev Vec := alloc.vec.Vec
variable {I T : Type} {copy : core.marker.Copy T}

def Pure (c : core.marker.Copy T) := ∀ t, c.cloneInst.clone t = .ok t

theorem push {xs ys : Vec T} {x : T} (h : alloc.vec.Vec.push xs x = .ok ys) :
    ys.val = xs.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h <;> simp at h
  subst ys
  simp

theorem cloned (pureCopy : Pure copy) {x y : Vec T}
    (h : alloc.vec.CloneVec.clone copy.cloneInst x = .ok y) : y.val = x.val := by
  unfold alloc.vec.CloneVec.clone Slice.clone at h
  obtain ⟨s,done,h⟩ := bind_inv h
  obtain ⟨z,cp,hs⟩ := bind_inv done
  have eq := List.clone_spec (l := x.slice.val) (clone := copy.cloneInst.clone)
    (fun t _ => pureCopy t)
  rw [cp,spec_ok] at eq
  simp at hs h
  subst s y
  simpa [alloc.vec.Vec.val] using eq.1

theorem extend (pureCopy : Pure copy) {x y z : Vec T}
    (h : alloc.vec.Vec.extend_from_slice copy.cloneInst x y.deref = .ok z) :
    z.val = x.val ++ y.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s,cp,hs⟩ := bind_inv h
    have eq := List.clone_spec (l := y.deref.val) (clone := copy.cloneInst.clone)
      (fun t _ => pureCopy t)
    rw [cp,spec_ok] at eq
    simp at hs
    subst z
    simpa [alloc.vec.Vec.deref] using eq.1
  · simp at h

abbrev Stack (I T : Type) := Vec (I × Vec T)

def contents (stack : Stack I T) := stack.val.reverse

theorem popped {stack rest : Stack I T} {x : I × Vec T}
    (h : walk.alloc.vec.Vec.pop alloc.alloc.Global stack = .ok (some x,rest)) :
    contents stack = x :: contents rest := by
  simp [walk.alloc.vec.Vec.pop] at h
  obtain ⟨last,rfl⟩ := h
  simp [contents]
  exact (List.dropLast_append_getLast? (l := stack.val) x last).symm

private theorem previous {i j : Usize} (pos : i > 0#usize)
    (sub : (i - 1#usize : Result Usize) = .ok j) : i.val = j.val + 1 := by
  change UScalar.sub i 1#usize = .ok j at sub
  unfold UScalar.sub at sub
  split at sub <;> simp at sub
  subst j
  change i.val = (BitVec.ofNat System.Platform.numBits (i.val - 1)).toNat + 1
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  · simp at pos; omega
  · have lt := i.bv.isLt
    change i.val < 2 ^ System.Platform.numBits at lt
    omega

theorem union {ci : core.marker.Copy I} (pureCopy : Pure copy)
    {xs ys : Stack I T} {alts : Slice I} {tags : Vec T} {i : Usize}
    (run : walk.walk_loop0_loop0 ci copy xs tags alts i = .ok ys) :
    contents ys = ((alts.val.take i.val).map (fun pc => (pc,tags))) ++ contents xs := by
  rw [walk.walk_loop0_loop0.eq_def] at run
  split at run
  · rename_i pos
    obtain ⟨j,sub,h⟩ := bind_inv run
    obtain ⟨pc,read,h⟩ := bind_inv h
    obtain ⟨v,clone,h⟩ := bind_inv h
    obtain ⟨zs,put,tail⟩ := bind_inv h
    have succ := previous pos sub
    have atJ := read_inv read
    have same : v = tags := by
      have eq := cloned pureCopy clone
      exact alloc.vec.Vec.ext v tags eq
    subst v
    rw [union pureCopy tail,succ,List.take_add_one]
    simp [contents,push put,atJ]
  · rename_i stop
    have zero : i.val = 0 := by simp at stop; omega
    simp at run
    simp [zero,run]
termination_by i.val
decreasing_by omega

end GateStudy.WalkVec
