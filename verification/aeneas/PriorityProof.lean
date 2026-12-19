import Priority
import Loops
import Spec.Routing

open Aeneas Aeneas.Std GateStudy.Loops
open GateStudy.Spec GateStudy.Spec.Routing

namespace GateStudy.PriorityProof

abbrev Marks := Usize → Bool

/-- The closure set is read by binary search in a sorted list of node IDs. -/
def member : core.ops.function.Fn Marks Usize Bool where
  FnMutInst := ⟨⟨fun m i => .ok (m i)⟩, fun m i => .ok (m i, m)⟩
  call m i := .ok (m i)

def visible (m : Marks) (r : priority.Predicate) :=
  m r.accept && !r.exclusions.val.any m

variable (m : Marks)

private theorem excluded (s : Slice Usize) (i : Usize) (xs : List Usize)
    (tail : s.val.drop i.val = xs) :
    priority.excluded_loop member s m i = .ok (xs.any m) := by
  induction xs generalizing i with
  | nil =>
    have stop : ¬ i < s.len := by simpa using tail
    rw [priority.excluded_loop.eq_def]
    simp [stop]
  | cons x xs ih =>
    obtain ⟨lt,at_i,j,add,rest⟩ := slice_step tail
    rw [priority.excluded_loop.eq_def]
    simp only [ite_eq_left lt, at_i, bind_ok, show member.call m x = .ok (m x) from rfl, add]
    cases hx : m x <;> simp [hx, ih _ rest]

private theorem scan (s : Slice priority.Predicate) (i : Usize) (xs : List priority.Predicate)
    (tail : s.val.drop i.val = xs) :
    priority.winner_loop member s m i = .ok ((xs.find? (visible m)).map priority.Predicate.id) := by
  induction xs generalizing i with
  | nil =>
    have stop : ¬ i < s.len := by simpa using tail
    rw [priority.winner_loop.eq_def]
    simp [stop]
  | cons x xs ih =>
    obtain ⟨lt,at_i,j,add,rest⟩ := slice_step tail
    have excl : priority.excluded member (alloc.vec.Vec.deref x.exclusions) m =
        .ok (x.exclusions.val.any m) := excluded m _ _ _ (by simp [alloc.vec.Vec.deref])
    rw [priority.winner_loop.eq_def]
    have get : member.call m x.accept = .ok (m x.accept) := rfl
    simp only [ite_eq_left lt, at_i, bind_ok, get, add, excl, ih _ rest]
    cases ha : m x.accept <;> cases he : x.exclusions.val.any m <;> simp [visible, ha, he]

theorem scan_correct (s : Slice priority.Predicate) :
    priority.winner member s m = .ok ((s.val.find? (visible m)).map priority.Predicate.id) :=
  scan m s _ _ rfl

variable {n : Nat} (rs : Rules n) (p : Path.Bytes)

/-- Compare the input-independent stable sort keys from machine_with. -/
def kind : Matcher → Nat
  | .exact _ => 0
  | .pattern .. => 1
  | .prefixPath _ => 2

def depth : Matcher → Nat
  | .prefixPath k => (Path.literal k).length
  | _ => 0

def earlier (i j : Fin n) :=
  let a := (rs i).matcher
  let b := (rs j).matcher
  kind a < kind b ∨
  (kind a = kind b ∧ (depth b < depth a ∨ (depth b = depth a ∧ i.val < j.val)))

private theorem fits (i : Fin n) (hit : eligible rs p i) :
    depth (rs i).matcher ≤ p.length := by
  simp only [eligible, matchRule] at hit
  split at hit
  · contradiction
  cases hm : (rs i).matcher with
  | exact | pattern => exact Nat.zero_le _
  | prefixPath k =>
    simp [hm, segment] at hit
    exact hit.1.length_le

/-- Static longest-prefix ordering agrees with the query-dependent rank,
    including ties by original route number. -/
theorem earlier_rank {i j : Fin n} (a : eligible rs p i)
    (b : eligible rs p j) (ord : earlier rs i j) :
    rank rs p i < rank rs p j := by
  have ai := fits rs p i a
  have bj := fits rs p j b
  have h : Routing.priority p (rs i).matcher < Routing.priority p (rs j).matcher ∨
      (Routing.priority p (rs i).matcher = Routing.priority p (rs j).matcher ∧ i.val < j.val) := by
    cases h₁ : (rs i).matcher <;> cases h₂ : (rs j).matcher <;>
      simp only [earlier, h₁, h₂, kind, depth, Routing.priority, true_and] at ai bj ord ⊢ <;> omega
  rcases h with lt | ⟨eq,lt⟩
  · exact rank_lt rs p lt
  · unfold rank
    rw [eq]
    exact Nat.add_lt_add_left lt _

variable (row : Fin n → priority.Predicate)

/-- In a pruned subset the marks for a dominated suffix may be gone.
    We require the NFA invariant only until the first eligible rule. -/
def Frontier : List (Fin n) → Prop
  | [] => True
  | i :: xs => visible m (row i) = eligible rs p i ∧
      (eligible rs p i = false → Frontier xs)

private theorem first (ids : List (Fin n)) (ordered : ids.Pairwise (earlier rs))
    (marks : Frontier m rs p row ids) :
    match ids.find? (visible m ∘ row) with
    | none => ∀ j ∈ ids, eligible rs p j = false
    | some i => eligible rs p i ∧ ∀ j ∈ ids, eligible rs p j → rank rs p i ≤ rank rs p j := by
  induction ids with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨before,order⟩ := List.pairwise_cons.mp ordered
    obtain ⟨head,rest⟩ := marks
    rw [List.find?_cons, Function.comp_apply, head]
    cases hit : eligible rs p i with
    | true =>
      refine ⟨hit, ?_⟩
      intro j mem hj
      rcases List.mem_cons.mp mem with rfl | later
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (earlier_rank rs p hit hj (before j later))
    | false =>
      have h := ih order (rest hit)
      cases e : tail.find? (visible m ∘ row) <;> rw [e] at h <;> simpa [hit] using h

/-- Link the extracted EOF scan to the independent minimum-rank definition.
    The subset construction still has to establish Frontier at each EOF. -/
theorem winner_correct (s : Slice priority.Predicate) (ids : List (Fin n))
    (layout : s.val = ids.map row)
    (original : ∀ i, (row i).id.val = i.val)
    (ordered : ids.Pairwise (earlier rs)) (covers : ∀ i, i ∈ ids)
    (marks : Frontier m rs p row ids) :
    ∃ out, priority.winner member s m = .ok out ∧
      out.map (fun id => id.val) = (Routing.winner rs p).map Fin.val := by
  refine ⟨_, scan_correct m s, ?_⟩
  have h := first m rs p row ids ordered marks
  rw [layout, List.find?_map]
  cases e : ids.find? (visible m ∘ row) with
  | none =>
    rw [e] at h
    rw [(miss_iff rs p).mpr (fun j => h j (covers j))]
    rfl
  | some i =>
    rw [e] at h
    have win := (winner_iff rs p i).mpr ⟨h.1, fun j => h.2 j (covers j)⟩
    rw [win]
    exact congrArg some (original i)

end GateStudy.PriorityProof

#print axioms GateStudy.PriorityProof.scan_correct
#print axioms GateStudy.PriorityProof.winner_correct
