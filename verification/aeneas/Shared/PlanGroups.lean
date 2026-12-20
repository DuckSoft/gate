import Shared.PlanProof
import Spec.Routing

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.Spec generator
namespace GateStudy.PlanGroups

abbrev Table := Slice (Option plans.Template)

def groups : Option plans.Template → List Nat
  | none => []
  | some t => t.groups.val.map UScalar.val

def used (table : Table) (i : Nat) :=
  plans.uses_groups table.val[i]?.join = .ok true

theorem test (p : Option plans.Template) :
    plans.uses_groups p = .ok (decide (groups p ≠ [])) := by
  cases p <;> simp [plans.uses_groups,alloc.vec.Vec.is_empty,groups,alloc.vec.Vec.length]

private theorem scan (table : Table) (i : Usize) (xs : List (Option plans.Template))
    (tail : table.val.drop i.val = xs) :
    plans.any_groups_loop table i = .ok (xs.any fun x => decide (groups x ≠ [])) := by
  induction xs generalizing i with
  | nil =>
    have stop : ¬ i < table.len := by simpa using tail
    rw [plans.any_groups_loop.eq_def]
    simp [stop]
  | cons x xs ih =>
    obtain ⟨lt,cell,j,inc,rest⟩ := slice_step tail
    rw [plans.any_groups_loop.eq_def]
    by_cases h : groups x = [] <;> simp [lt,cell,test,h,inc,ih j rest]

variable {n : Nat} {rules : Routing.Rules n} {table : Table}

structure Aligned (rules : Routing.Rules n) (table : Table) : Prop where
  count : table.val.length = n
  slots : ∀ i : Fin n, groups table.val[i.val]?.join = (rules i).matcher.groups

theorem active (h : Aligned rules table) (i : Fin n) :
    used table i.val ↔ (rules i).matcher.groups ≠ [] := by
  simp [used,test,h.slots]

theorem empty (h : Aligned rules table) (run : plans.any_groups table = .ok false)
    (i : Fin n) : (rules i).matcher.groups = [] := by
  rw [plans.any_groups,scan table _ table.val rfl] at run
  have inside : i.val < table.val.length := by rw [h.count]; exact i.isLt
  rw [← h.slots i,List.getElem?_eq_getElem inside,Option.join_some]
  simp at run
  exact run _ (List.getElem_mem _)

#print axioms test
#print axioms active
#print axioms empty
end GateStudy.PlanGroups
