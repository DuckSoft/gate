import Router.Funs
import Shared.WalkVec

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.WalkVec
namespace GateStudy.SelectIds

def indices : Nat → List Bool → List Nat
  | _, [] => []
  | n, false::xs => indices (n+1) xs
  | n, true::xs => n :: indices (n+1) xs

theorem mem (m n : Nat) (xs : List Bool) :
    m ∈ indices n xs ↔ n ≤ m ∧ xs[m-n]? = some true := by
  induction xs generalizing n with
  | nil => simp [indices]
  | cons x xs ih =>
    rcases Nat.lt_trichotomy m n with lt | rfl | gt
    · cases x <;> simp [indices,ih,show ¬n ≤ m by omega,show ¬n+1 ≤ m by omega,show m ≠ n by omega]
    · cases x <;> simp [indices,ih]
    · have eq : m-n = m-(n+1)+1 := by omega
      cases x <;> simp [indices,ih,eq,gt.le,gt,show m ≠ n by omega]

theorem unique (n : Nat) (xs : List Bool) : (indices n xs).Nodup := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons x xs ih => cases x <;> simp [indices,ih,mem]

variable {table : Slice Bool} {out ids : Vec Usize} {i : Usize}

theorem loop (xs : List Bool) (rest : table.val.drop i.val = xs)
    (run : state.selected_loop table out i = .ok ids) :
    ids.val.map UScalar.val = out.val.map UScalar.val ++ indices i.val xs := by
  induction xs generalizing out i with
  | nil =>
    have done : ¬ i < table.len := by simpa using rest
    rw [state.selected_loop.eq_def] at run
    simp [done] at run
    subst ids; simp [indices]
  | cons x xs ih =>
    obtain ⟨lt,at_i,j,inc,tail⟩ := slice_step rest
    rw [state.selected_loop.eq_def] at run
    cases x <;> simp only [ite_eq_left lt,at_i,bind_ok,inc,Bool.false_eq_true,↓reduceIte] at run
    · exact (ih tail run).trans (by rw [indices,next_inv inc])
    · obtain ⟨added,write,run⟩ := bind_inv run
      rw [ih tail run,push write]
      simp [indices,next_inv inc]

theorem selected (run : state.selected table = .ok ids) :
    ids.val.Nodup ∧ (∀ q : Usize, q ∈ ids.val ↔ table.val[q.val]? = some true) ∧
      (table.val[0]? = some true → ids.val.head? = some 0#usize) := by
  have eq : ids.val.map UScalar.val = indices 0 table.val := by
    simpa [alloc.vec.Vec.new,alloc.vec.Vec.val,alloc.vec.Vec.from] using
      loop (table := table) (i := 0#usize) (out := alloc.vec.Vec.new Usize)
        table.val (by simp) run
  refine ⟨List.Nodup.of_map _ (eq.symm ▸ unique 0 table.val),?_,?_⟩
  · intro q
    have test := mem q.val 0 table.val
    rw [← eq] at test
    simp at test
    exact ⟨fun h => test.mp ⟨q,h,rfl⟩,fun h => by
      obtain ⟨p,hp,same⟩ := test.mpr h
      rwa [← UScalar.eq_of_val_eq same]⟩
  · intro head
    have h := congrArg List.head? eq
    cases ht : table.val with
    | nil => simp [ht] at head
    | cons x xs =>
      simp [ht] at head
      subst x
      cases e : ids.val with
      | nil => simp [e,ht,indices] at h
      | cons a as' =>
        simp [e,ht,indices] at h
        exact congrArg some (UScalar.eq_of_val_eq (by simpa using h))

end GateStudy.SelectIds
#print axioms GateStudy.SelectIds.selected
