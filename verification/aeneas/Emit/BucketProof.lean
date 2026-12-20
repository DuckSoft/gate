import Plain.StateProof

open Aeneas Aeneas.Std GateStudy.WalkVec GateStudy.Loops GateStudy.GroupProof
open GateStudy.selectors.native alloc.collections.btree.map
namespace GateStudy.BucketProof

abbrev Dict := BTreeMap Usize (Vec Usize) alloc.alloc.Global
abbrev Entry := GateStudy.alloc.collections.btree.map.entry.Entry Usize (Vec Usize) alloc.alloc.Global

def get (v : Option (Vec Usize)) : Vec Usize := v.getD (alloc.vec.Vec.new Usize)

def update (d : Dict) (i : Usize) (v : Vec Usize) : Dict :=
  fun k => if k = i then .ok (some v) else d k

theorem edit (d : Dict) (i : Usize) (v : Option (Vec Usize)) (h : d i = .ok v) :
    ∃ e : Entry, ∃ back save,
      BTreeMap.entry alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdUsize
        d i = .ok (e,back) ∧
      entry.Entry.or_default core.cmp.OrdUsize (alloc.vec.Vec.Insts.CoreDefaultDefault Usize)
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone e = .ok (get v,save) ∧
      ∀ w : Vec Usize, back (save w) = update d i w := by
  let save : Vec Usize → Entry := .Occupied
  let back := writeBack core.cmp.OrdUsize d i
  refine ⟨v.elim (.Vacant ()) .Occupied,back,save,?_,?_,?_⟩
  · rw [BTreeMap.entry,h,bind_ok]
  · cases v <;> simp only [Option.elim,entry.Entry.or_default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok] <;> rfl
  · intro w
    funext k
    simp only [back,writeBack,save,bind_ok,update]
    cases eq : compare k.val i.val with
    | lt =>
      have ne : k ≠ i := by intro h; simp [h] at eq
      simp [eq,ne]
    | eq =>
      have same : k = i := UScalar.eq_of_val_eq (by simpa using eq)
      simp [same]
    | gt =>
      have ne : k ≠ i := by intro h; simp [h] at eq
      simp [eq,ne]

def Stored (d : Dict) (key : Nat → Usize) (xs : List Nat) : Prop :=
  ∀ k, ∃ v, d k = .ok v ∧ (get v).val.map UScalar.val = bucket key xs k ∧
    (v.isSome ↔ k ∈ xs.map key)

variable {row : state.State} {d result : Dict} {b i : Usize} {key : Nat → Usize} {xs : List Nat}

theorem inserted (stored : Stored d key xs) (hit : key b.val = i)
    {v w} (old : d i = .ok v) (add : alloc.vec.Vec.push (get v) b = .ok w) :
    Stored (update d i w) key (xs ++ [b.val]) := by
  intro k
  by_cases same : k = i
  · subst k
    obtain ⟨u,look,eq,_⟩ := stored i
    rw [old] at look
    have vu : v = u := by simpa using look
    subst u
    refine ⟨some w,by simp [update],?_,by simp [hit]⟩
    change w.val.map UScalar.val = _
    rw [WalkVec.push add,List.map_append,eq,GroupProof.push,hit]
    simp
  · obtain ⟨u,look,eq,mem⟩ := stored k
    exact ⟨u,by simp [update,same,look],by simp [GroupProof.push,hit,Ne.symm same,eq],
      by simpa [hit,same] using mem⟩

def target (row : state.State) (n : Nat) := row.next.val[n]?.getD 0#usize

theorem loop {d : Dict} {b : Usize} (run : groups_loop row d b = .ok result) (bound : b.val ≤ 128)
    (stored : Stored d (target row) (List.range b.val)) :
    Stored result (target row) (List.range 128) := by
  rw [groups_loop.eq_def] at run
  split at run
  · rename_i lt
    have small : b.val < 128 := by simpa [state.ALPHABET] using lt
    obtain ⟨i,read,run⟩ := bind_inv run
    obtain ⟨v,lookup,_⟩ := stored i
    obtain ⟨e,back,save,entry,deflt,updated⟩ := edit d i v lookup
    obtain ⟨⟨e',back'⟩,call,run⟩ := bind_inv run
    rw [entry] at call
    have first : (e,back) = (e',back') := by simpa using call
    cases first
    obtain ⟨⟨vec,save'⟩,call,run⟩ := bind_inv run
    rw [deflt] at call
    have second : (get v,save) = (vec,save') := by simpa using call
    cases second
    obtain ⟨w,add,run⟩ := bind_inv run
    obtain ⟨next,inc,run⟩ := bind_inv run
    dsimp only at run
    rw [updated] at run
    have step := next_inv inc
    apply loop run (by omega)
    rw [step,List.range_succ]
    exact inserted stored (by simp [target,StateProof.read read]) lookup add
  · rename_i stop
    have ge : 128 ≤ b.val := by simpa [state.ALPHABET] using stop
    have done : d = result := by simpa using run
    rwa [← done,Nat.le_antisymm ge bound]
termination_by 128 - b.val
decreasing_by omega

theorem grouped (run : groups row = .ok result) :
    Stored result (target row) (List.range' 0 128) := by
  rw [groups,BTreeMapKVGlobal.new,bind_ok] at run
  rw [← List.range_eq_range']
  apply loop run (by simp)
  intro k
  exact ⟨none,rfl,by simp [get,alloc.vec.Vec.new,alloc.vec.Vec.val,alloc.vec.Vec.from,bucket],by simp⟩

end GateStudy.BucketProof
#print axioms GateStudy.BucketProof.grouped
