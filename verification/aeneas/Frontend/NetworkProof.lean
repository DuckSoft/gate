import Frontend.TrieProof
import TDFA.Predicate

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.TDFA.Fragment GateStudy.TrieProof
open GateStudy.ClosureProof GateStudy.TableProof GateStudy.SubsetProof
namespace GateStudy.NetworkProof

/-- A cursor is the consumed prefix. The network constrains the set of
    cursors at each actual graph node, including the end-only closure. -/
def network (g : Graph) (p : Path128) : Net Nat Path128 := fun mark =>
  (∀ x (u v : Usize) stop, (stop = true → x = p) →
    Step g x.isEmpty stop u v → mark u.val x → mark v.val x) ∧
  (∀ x (b : Fin 128) (u v : Usize), x ≠ p → ByteEdge g (mask b) u v →
    mark u.val x → mark v.val (x ++ [b]))

variable {g : Graph} {p x : Path128} {u v : Usize}

private theorem end_enabled {start stop : Bool} (edge : Step g start stop u v) :
    Step g start true u v := by
  obtain ⟨row,atRow,member⟩ := edge
  obtain ⟨⟨e,w⟩,h,rfl⟩ := List.mem_map.mp member
  obtain ⟨mem,test⟩ := List.mem_filter.mp h
  refine ⟨row,atRow,List.mem_map.mpr ⟨(e,w),List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩⟩
  cases e <;> simp_all [enabled]

def reached (g : Graph) (p : Path128) : Label Nat Path128 := fun i x =>
  ∃ q : Usize, q.val = i ∧ (active g x q ∨ (x = p ∧ finalAt g p q))

theorem closed (g : Graph) (p : Path128) : network g p (reached g p) := by
  constructor
  · rintro x u v stop atEnd edge ⟨q,eq,h⟩
    obtain rfl := UScalar.eq_of_val_eq eq
    refine ⟨v,rfl,?_⟩
    rcases h with h | ⟨rfl,h⟩
    · cases stop with
      | false => exact .inl ((last _ _ _).mpr (.inr (.inr ⟨q,h,edge⟩)))
      | true =>
        obtain rfl := atEnd rfl
        exact .inr ⟨rfl,(endStep _ _ _).mpr (.inr ⟨q,(endStep _ _ _).mpr (.inl h),edge⟩)⟩
    · exact .inr ⟨rfl,(endStep _ _ _).mpr (.inr ⟨q,h,end_enabled edge⟩)⟩
  · rintro x b u v before edge ⟨q,eq,h⟩
    obtain rfl := UScalar.eq_of_val_eq eq
    exact ⟨v,rfl,.inl ((last _ _ _).mpr (.inr (.inl ⟨x,b,q,rfl,h.resolve_right
      (fun z => before z.1),edge⟩)))⟩

variable {mark : Label Nat Path128} (net : network g p mark)

include net in
private theorem epsilon {stop : Bool} (endOk : stop = true → x = p)
    (start : mark u.val x) (path : Reach g x.isEmpty stop [u] v) : mark v.val x := by
  induction path with
  | seed mem => rwa [List.mem_singleton.mp mem]
  | step _ edge ih => exact net.1 _ _ _ _ endOk edge ih

include net in
private theorem on_prefix (root : mark 0 []) (room : x.length ≤ p.length)
    (h : active g x v) : mark v.val x := by
  induction x using List.reverseRecOn generalizing v with
  | nil => exact epsilon net (stop := false) (by simp) (u := 0#usize) root h
  | append_singleton xs b ih =>
    unfold active at h
    rw [List.map_append,List.map_singleton,full_append] at h
    obtain ⟨q,prior,w,byte,path⟩ := h
    simp at room
    have ne : xs ≠ p := by rintro rfl; omega
    have step := net.2 xs b q w ne byte (ih (by omega) prior)
    exact epsilon net (stop := false) (by simp) step (by simpa using path)

theorem accepts (g : Graph) (p : Path128) (v : Usize) :
    finalAt g p v ↔ Predicate.Can (network g p) 0 v.val [] p := by
  constructor
  · rintro ⟨u,h,path⟩ mark net root
    exact epsilon net (x := p) (stop := true) (by simp) (on_prefix net (x := p) (v := u) root (by omega) h) path
  · intro can
    obtain ⟨q,eq,h⟩ := can _ (closed g p) ⟨0#usize,rfl,.inl (Reach.seed (by simp))⟩
    obtain rfl := UScalar.eq_of_val_eq eq
    exact h.elim (fun seen => (endStep _ _ _).mpr (.inl seen)) And.right

#print axioms GateStudy.NetworkProof.accepts
end GateStudy.NetworkProof
