import Frontend.OwnerProof
import Frontend.AllocationProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.OwnerProof GateStudy.ActivityProof
namespace GateStudy.MarkProof

variable {s t : Owners} {ws : List Write} {rank : Usize}

private theorem label_one (w : Write) (prev : Builder s.val ws)
    (new : w.node ∉ ws.map Write.node)
    (put : Slice.update s w.node (some (w.rank,w.kind.part)) = .ok t) :
    Builder t.val (ws ++ [w]) := by
  unfold Slice.update at put
  split at put <;> simp at put
  subst t
  simp
  rename_i read
  refine .label prev w (List.getElem?_eq_some_iff.mp read).choose ?_
  intro j k h
  exact new (List.mem_map.mpr ⟨_,(recorded prev _ j k).mp h,rfl⟩)

def marks (rank : Usize) (xs : List Usize) :=
  xs.map fun q => Write.mk q rank .marker

private theorem loop (xs : Slice Usize) (i : Usize) (ys : List Usize)
    (rest : xs.val.drop i.val = ys)
    (prev : Builder s.val ws) (unique : (ws.map Write.node ++ ys).Nodup)
    (run : pruning.label_loop s rank xs i = .ok t) :
    Builder t.val (ws ++ marks rank ys) := by
  induction ys generalizing i ws s with
  | nil =>
    have stop : ¬ i < xs.len := by simpa using rest
    rw [pruning.label_loop.eq_def] at run
    simp [stop] at run
    subst t
    simpa [marks] using prev
  | cons x ys ih =>
    obtain ⟨lt,cell,k,inc,tail⟩ := slice_step rest
    rw [pruning.label_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨m,put,go⟩ := bind_inv run
    have fresh : x ∉ ws.map Write.node := fun h =>
      (List.nodup_append.mp unique).2.2 x h x (by simp) rfl
    have next := label_one ⟨x,rank,.marker⟩ prev fresh put
    simpa [marks] using ih k tail next (by simpa using unique) go

theorem label {p : priority.Predicate} (prev : Builder s.val ws)
    (unique : (ws.map Write.node ++ p.accept :: p.exclusions.val).Nodup)
    (run : pruning.label s rank p.accept p.exclusions.slice = .ok t) :
    Builder t.val (ws ++ writes rank p) := by
  unfold pruning.label at run
  obtain ⟨m,put,go⟩ := bind_inv run
  have fresh : p.accept ∉ ws.map Write.node := fun h =>
    (List.nodup_append.mp unique).2.2 p.accept h p.accept (by simp) rfl
  have next := label_one ⟨p.accept,rank,.accept⟩ prev fresh put
  simpa [marks,writes] using loop p.exclusions.slice 0#usize p.exclusions.val
    (by simp [alloc.vec.Vec.val]) next (by simpa using unique) go

/-- Each successful allocation appends an unlabelled owner. No index
    equality or vector update is assumed in the postcondition. -/
theorem alloc {g g' : AllocationProof.Adj} {o o' : alloc.vec.Vec Owner} {v : Usize}
    {owner : Owner} (prev : Builder o.val ws)
    (plain : ∀ j k, owner ≠ some (j,Kind.part k))
    (run : closure.new_node g o owner = .ok (v,g',o')) :
    Builder o'.val ws := by
  unfold closure.new_node at run
  obtain ⟨_,_,run⟩ := bind_inv run
  obtain ⟨_,put,run⟩ := bind_inv run
  simp at run
  obtain ⟨_,_,rfl⟩ := run
  rw [WalkVec.push put]
  exact .alloc prev plain

private theorem unused {xs} (prev : Builder xs ws) (q : Usize)
    (fresh : xs.length ≤ q.val) : q ∉ ws.map Write.node := by
  intro member
  obtain ⟨⟨v,j,k⟩,h,rfl⟩ := List.mem_map.mp member
  have atRow := (recorded prev v j k).mpr h
  rw [List.getElem?_eq_none fresh] at atRow
  contradiction

theorem unique {xs} (prev : Builder xs ws) : (ws.map Write.node).Nodup := by
  induction prev with
  | empty => simp
  | alloc _ _ ih => exact ih
  | label prev w room new ih =>
    simp [List.nodup_append,ih]
    intro q h eq
    obtain ⟨v,j,k⟩ := q
    have eqNode : v = w.node := UScalar.eq_of_val_eq eq
    subst v
    exact new j k ((recorded prev _ j k).mpr h)

/-- The accept node and each exclusion terminal are returned by a
    fresh allocation for the current rule, in increasing order. -/
theorem add {p : priority.Predicate} {old : List Owner}
    (prior : Builder old ws) (expanded : Builder s.val ws)
    (new : ∀ x ∈ p.accept :: p.exclusions.val, old.length ≤ x.val)
    (ordered : (p.accept :: p.exclusions.val).Pairwise (fun a b => a.val < b.val))
    (run : pruning.label s rank p.accept p.exclusions.slice = .ok t) :
    Builder t.val (ws ++ writes rank p) := by
  apply label expanded _ run
  refine List.nodup_append.mpr ⟨unique prior,ordered.imp (fun lt eq => ?_),?_⟩
  · subst_vars; omega
  · intro x hx y hy eq
    subst y
    exact unused prior x (new x hy) hx

/-- A block of node allocations between successive predicate rows.
    Bounds on the assigned IDs follow from the actual vector lengths. -/
inductive Grow : List Owner → List Owner → Prop where
  | refl {xs} : Grow xs xs
  | push {xs g g' o o' v owner} : Grow xs (alloc.vec.Vec.val (o : alloc.vec.Vec Owner)) →
      (∀ j k, owner ≠ some (j,Kind.part k)) →
      closure.new_node g o owner = .ok (v,g',o') → Grow xs o'.val

theorem Grow.keep {xs ys : List Owner} (grow : Grow xs ys) (prev : Builder xs ws) :
    Builder ys ws := by
  induction grow with
  | refl => exact prev
  | push _ plain call ih => exact alloc ih plain call

variable {n : Nat} {ids : List (Fin n)} {slot : Fin n → Usize}
    {row : Fin n → priority.Predicate}

/-- Each row starts at the previous array length. The accept terminal
    and exclusion terminals are allocated in that order. -/
inductive Rows (slot : Fin n → Usize) (row : Fin n → priority.Predicate) :
    List (Fin n) → Owners → Prop where
  | root {o : Owners} : o.val = [none] → Rows slot row [] o
  | next {is i o before after} : Rows slot row is o →
      Grow o.val before.val →
      (∀ x ∈ (row i).accept :: (row i).exclusions.val, o.val.length ≤ x.val) →
      ((row i).accept :: (row i).exclusions.val).Pairwise (fun a b => a.val < b.val) →
      pruning.label before (slot i) (row i).accept (row i).exclusions.slice = .ok after →
      Rows slot row (is ++ [i]) after

theorem Rows.build (rows : Rows slot row ids t) :
    Builder t.val (ids.flatMap (fun i => writes (slot i) (row i))) := by
  induction rows with
  | root init =>
    rw [init]
    exact .alloc .empty (by simp)
  | @next is i o before after _ grow fresh ordered run ih =>
    simpa using add (p := row i) ih (grow.keep ih) fresh ordered run

def Rows.layout (rows : Rows slot row ids t) : Layout (view t) ids slot row :=
  ⟨t,rfl,rows.build⟩

#print axioms GateStudy.MarkProof.alloc
#print axioms GateStudy.MarkProof.add
#print axioms GateStudy.MarkProof.Rows.build
end GateStudy.MarkProof
