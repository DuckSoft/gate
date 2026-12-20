import Frontend.ActivityProof

open Aeneas Aeneas.Std GateStudy.ActivityProof GateStudy.PruningProof
namespace GateStudy.OwnerProof

/-- Only these two labels are written into already allocated entries.
    Main and exclusion nodes, including the designated endpoints, are
    appended before relabelling. A shared trie node has no owner. -/
inductive Kind where
  | accept | marker

def Kind.part : Kind → pruning.Part
  | .accept => .Accept
  | .marker => .Marker

structure Write where
  node : Usize
  rank : Usize
  kind : Kind

inductive Builder : List Owner → List Write → Prop
  | empty : Builder [] []
  | alloc {xs ws x} (prev : Builder xs ws)
      (plain : ∀ j k, x ≠ some (j,Kind.part k)) : Builder (xs ++ [x]) ws
  | label {xs ws} (prev : Builder xs ws) (w : Write)
      (room : w.node.val < xs.length)
      (new : ∀ j k, xs[w.node.val]? ≠ some (some (j,Kind.part k))) :
      Builder (xs.set w.node.val (some (w.rank,w.kind.part))) (ws ++ [w])

private theorem pair (a b : Kind) : a.part = b.part ↔ a = b := by
  cases a <;> cases b <;> simp [Kind.part]

theorem recorded {xs ws} (built : Builder xs ws) (q j : Usize) (k : Kind) :
    xs[q.val]? = some (some (j,k.part)) ↔ ⟨q,j,k⟩ ∈ ws := by
  induction built with
  | empty => simp
  | @alloc xs ws x prev plain ih =>
    by_cases inside : q.val < xs.length
    · rw [List.getElem?_append_left inside,ih]
    · rw [List.getElem?_append_right (by omega)]
      rw [← ih,List.getElem?_eq_none (by omega : xs.length ≤ q.val)]
      cases q.val - xs.length <;> simp [plain]
  | @label xs ws prev w room new ih =>
    rw [List.getElem?_set,List.mem_append,List.mem_singleton]
    obtain ⟨v,i,t⟩ := w
    by_cases eq : v = q
    · subst v
      have no := (not_congr ih).mp (new j k)
      simp [room,no,pair,eq_comm]
    · have ne : v.val ≠ q.val := fun h => eq (UScalar.eq_of_val_eq h)
      simp [ne,ih,Ne.symm ne]
variable {n : Nat} {ids : List (Fin n)} {slot : Fin n → Usize}
    {row : Fin n → priority.Predicate} {v : View Usize}

/-- Successful Nfa::add writes one accept endpoint followed by the
    exclusion endpoints. Other allocations may interleave freely. -/
def writes (rank : Usize) (p : priority.Predicate) : List Write :=
  ⟨p.accept,rank,.accept⟩ :: p.exclusions.val.map fun q => ⟨q,rank,.marker⟩

structure Layout (v : View Usize) (ids : List (Fin n)) (slot : Fin n → Usize)
    (row : Fin n → priority.Predicate) where
  owners : Owners
  layout : view owners = v
  build : Builder owners.val (ids.flatMap (fun i => writes (slot i) (row i)))

private theorem injective (covers : ∀ i, i ∈ ids)
    (indices : ids.map (fun i => (slot i).val) = List.range' 0 ids.length) :
    Function.Injective slot := by
  have nd : (ids.map (fun i => (slot i).val)).Nodup := by rw [indices]; exact List.nodup_range'
  intro i j eq
  obtain ⟨a,ha,ai⟩ := List.mem_iff_getElem.mp (covers i)
  obtain ⟨b,hb,bj⟩ := List.mem_iff_getElem.mp (covers j)
  have same : a = b := by
    apply nd.getElem_inj_iff (hi := by simpa) (hj := by simpa) |>.mp
    simp [ai,bj,eq]
  subst b
  exact ai.symm.trans bj

private theorem owned (o : Owners) (q rank : Usize) (part : pruning.Part) :
    o.val[q.val]? = some (some (rank,part)) ↔
      (view o).owner q = some rank ∧ (belongs o q).map Prod.snd = some part := by
  simp only [view,belongs]
  cases o.val[q.val]? with
  | none => simp
  | some entry => cases entry <;> simp [Prod.ext_iff]

theorem Layout.endpoints (l : Layout v ids slot row) (covers : ∀ i, i ∈ ids)
    (indices : ids.map (fun i => (slot i).val) = List.range' 0 ids.length)
    (i : Fin n) (q : Usize) :
    (q = (row i).accept ↔ v.owner q = some (slot i) ∧ v.accept q) ∧
    (q ∈ (row i).exclusions.val ↔ v.owner q = some (slot i) ∧ v.marker q) := by
  have inj := injective covers indices
  have mem (k : Kind) :
      l.owners.val[q.val]? = some (some (slot i,k.part)) ↔
        (⟨q,slot i,k⟩ : Write) ∈ writes (slot i) (row i) := by
    rw [recorded l.build,List.mem_flatMap]
    constructor
    · rintro ⟨j,_,h⟩
      have eq : slot i = slot j := by
        rcases List.mem_cons.mp h with eq|tail
        · exact congrArg Write.rank eq
        · obtain ⟨a,_,eq⟩ := List.mem_map.mp tail
          exact congrArg Write.rank eq.symm
      obtain rfl := inj eq
      exact h
    · exact fun h => ⟨i,covers i,h⟩
  have a := mem .accept
  have b := mem .marker
  rw [owned] at a b
  rw [← l.layout]
  constructor
  · simpa [writes,Kind.part,view] using a.symm
  · simpa [writes,Kind.part,view] using b.symm

#print axioms recorded
#print axioms Layout.endpoints
end GateStudy.OwnerProof
