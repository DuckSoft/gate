import Frontend.ClassesProof

open Aeneas Aeneas.Std GateStudy.TableProof GateStudy.ClassesProof
namespace GateStudy.RepresentativeProof

abbrev Key := List Bool
abbrev Dictionary := Key → Option Nat

/-- Each map entry stores the input byte where a signature first
    appeared, not the number of distinct signatures seen so far. -/
def record (d : Dictionary) (key : Key) (i : Nat) : Dictionary :=
  fun x => if x = key then some i else d x

inductive History : List Key → List Usize → Dictionary → Prop where
  | empty : History [] [] (fun _ => none)
  | hit {xs ids d key} {i : Usize} : History xs ids d → d key = some i.val →
      History (xs ++ [key]) (ids ++ [i]) d
  | miss {xs ids d key} {i : Usize} : History xs ids d → d key = none → i.val = xs.length →
      History (xs ++ [key]) (ids ++ [i]) (record d key i.val)

structure Invariant (xs : List Key) (ids : List Usize) (d : Dictionary) : Prop where
  lookup : ∀ k, d k = if k ∈ xs then some (xs.idxOf k) else none
  length : ids.length = xs.length
  get : ∀ (j : Nat) k, xs[j]? = some k → ∃ i : Usize, ids[j]? = some i ∧ i.val = xs.idxOf k

variable {xs : List Key} {ids : List Usize} {d : Dictionary}

private theorem keep {k : Key} {d' : Dictionary} {i : Usize}
    (inv : Invariant xs ids d) (chosen : i.val = xs.idxOf k)
    (entry : d' k = some i.val) (other : ∀ y, y ≠ k → d' y = d y) :
    Invariant (xs ++ [k]) (ids ++ [i]) d' := by
  have position : (xs ++ [k]).idxOf k = xs.idxOf k := by
    by_cases h : k ∈ xs
    · exact List.idxOf_append_of_mem h
    · simp [List.idxOf_append,h]
  constructor
  · intro y
    by_cases eq : y = k
    · subst y; simp [entry,chosen,position]
    rw [other _ eq,inv.lookup]
    by_cases present : y ∈ xs
    · simp [present,List.idxOf_append_of_mem present]
    · simp [present,eq]
  · simp [inv.length]
  · intro j y h
    by_cases lt : j < xs.length
    · rw [List.getElem?_append_left lt] at h
      rw [List.getElem?_append_left (by rw [inv.length]; exact lt),
        List.idxOf_append_of_mem (List.mem_of_getElem? h)]
      exact inv.get _ _ h
    · have small := (List.getElem?_eq_some_iff.mp h).choose
      simp at small
      have eq : j = xs.length := by omega
      subst j
      simp at h
      subst y
      exact ⟨i,by rw [← inv.length];simp,by rw [position,chosen]⟩

theorem valid (built : History xs ids d) : Invariant xs ids d := by
  induction built with
  | empty => exact ⟨by simp,rfl,by simp⟩
  | @hit xs ids d k i _ found ih =>
    apply keep ih _ found (by simp)
    rw [ih.lookup] at found
    split at found <;> simp_all
  | @miss xs ids d k i _ absent next ih =>
    have fresh : k ∉ xs := by
      rw [ih.lookup] at absent
      split at absent <;> simp_all
    exact keep ih (next.trans (List.idxOf_eq_length fresh).symm)
      (by simp [record]) (by simp [record];grind)

theorem slot {tests : List U128} (built : History (signatures tests) ids d) (b : Fin 128) :
    ∃ i : Usize, ids[b.val]? = some i ∧ i.val = (rep tests b).val := by
  apply (valid built).get b.val (signature tests (mask b))
  rw [List.getElem?_eq_getElem (by rw [signatures,List.length_ofFn]; exact b.isLt)]
  exact congrArg some (List.getElem_ofFn (f := fun x : Fin 128 => signature tests (mask x))
    (i := b.val) (by rw [List.length_ofFn]; exact b.isLt))

#print axioms GateStudy.RepresentativeProof.slot
end GateStudy.RepresentativeProof
