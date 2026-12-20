import Frontend.LiveProof
import Frontend.DfaProof
open Aeneas Aeneas.Std GateStudy.Loops GateStudy.LiveProof GateStudy.ControlProof
namespace GateStudy.ReverseProof

variable {s t e f : Rows} {q x : Usize} {dest : Slice Usize}

private theorem write {v w : Queue} {back : Queue → Rows}
    (read : s.index_mut_usize x = .ok (v,back)) (app : v.push q = .ok w)
    (i j : Usize) : Step (back w) i j ↔ Step s i j ∨ (i = x ∧ j = q) := by
  unfold Slice.index_mut_usize at read
  obtain ⟨old,ok,ret⟩ := bind_inv read
  have cell := read_inv ok
  simp at ret
  obtain ⟨rfl,rfl⟩ := ret
  have inside := (List.getElem?_eq_some_iff.mp cell).choose
  by_cases eq : i = x
  · subst i
    simp [Step,Slice.set,Slice.setAtNat,inside,(List.getElem?_eq_some_iff.mp cell).choose_spec,LiveProof.push app]
  · have diff : x.val ≠ i.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
    simp [Step,Slice.set,Slice.setAtNat,diff,eq]

private theorem edges (i : Usize) (xs : List Usize) (tail : dest.val.drop i.val = xs)
    (run : live.index_loop s q dest i = .ok t) (a b : Usize) :
    Step t a b ↔ Step s a b ∨ (a ∈ xs ∧ b = q) := by
  induction xs generalizing s i with
  | nil =>
    have stop : ¬ i < dest.len := by simpa using tail
    rw [live.index_loop.eq_def] at run
    simp [stop] at run
    simp [run]
  | cons x xs ih =>
    obtain ⟨lt,cell,j,inc,rest⟩ := slice_step tail
    rw [live.index_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨⟨v,back⟩,read,run⟩ := bind_inv run
    obtain ⟨w,app,run⟩ := bind_inv run
    rw [ih j rest run,write read app,List.mem_cons]
    grind

theorem index {winner : Option U32} (run : live.index s e q winner dest = .ok (t,f))
    (i j : Usize) :
    (Step t i j ↔ Step s i j ∨ (i ∈ dest.val ∧ j = q)) ∧
    (Step f i j ↔ Step e i j ∨ (winner.map UScalar.val = some i.val ∧ j = q)) := by
  unfold live.index at run
  obtain ⟨ends,h,run⟩ := bind_inv run
  obtain ⟨pred,loop,ret⟩ := bind_inv run
  simp at ret
  obtain ⟨rfl,rfl⟩ := ret
  refine ⟨edges _ _ rfl loop i j,?_⟩
  cases winner with
  | none => simp at h; simp [h]
  | some id =>
    simp only [lift,bind_ok] at h
    obtain ⟨⟨v,back⟩,read,h⟩ := bind_inv h
    obtain ⟨w,app,h⟩ := bind_inv h
    simp at h
    subst ends
    rw [write read app]
    have cast : (UScalar.cast .Usize id).val = id.val := by scalar_tac
    have same : i = UScalar.cast .Usize id ↔ id.val = i.val := by
      rw [← cast]
      exact ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h.symm⟩
    simp [same]

variable {A : Type} {w : View A (Option U32)} {xs : List A}

/-- The standard sort and dedup on the graphic subarray preserve its
    set of values. No column order is required after this operation. -/
def destinations (w : View A (Option U32)) (a : A) (ds : Slice Usize) :=
  ∀ x, x ∈ ds.val ↔ ∃ k : Usize, k < 94#usize ∧ ((DfaProof.graphicView w).edge a k).1 = x

inductive Scan (w : View A (Option U32)) : List A → Rows → Rows → Prop
  | start {p ends} : Scan w [] p ends
  | add {xs p ends q a ds p' ends'} : Scan w xs p ends → q.val = xs.length →
      destinations w a ds → live.index p ends q (w.output a) ds = .ok (p',ends') →
      Scan w (xs ++ [a]) p' ends'

theorem coverage (log : Scan w xs s e) (q : Usize) (a : A) (cell : xs[q.val]? = some a) :
    (∀ k : Usize, k < 94#usize → Step s ((DfaProof.graphicView w).edge a k).1 q) ∧
    (∀ id : Usize, (w.output a).map UScalar.val = some id.val → Step e id q) := by
  induction log with
  | start => simp at cell
  | @add xs p ends i b ds p' ends' _ eq same run ih =>
    by_cases prev : q.val < xs.length
    · rw [List.getElem?_append_left prev] at cell
      obtain ⟨edge,win⟩ := ih cell
      exact ⟨fun k h => ((index run _ _).1).mpr (.inl (edge k h)),
        fun id h => ((index run _ _).2).mpr (.inl (win id h))⟩
    · have inside := (List.getElem?_eq_some_iff.mp cell).choose
      simp at inside
      have ix : q = i := UScalar.eq_of_val_eq (by omega)
      subst i
      rw [List.getElem?_append_right (by omega),eq,Nat.sub_self] at cell
      obtain rfl := Option.some.inj cell
      exact ⟨fun k h => ((index run _ _).1).mpr (.inr ⟨(same _).mpr ⟨k,h,rfl⟩,rfl⟩),
        fun id h => ((index run _ _).2).mpr (.inr ⟨h,rfl⟩)⟩

theorem graphic (log : Scan w xs s e) (q : Usize) (a : A) (cell : xs[q.val]? = some a)
    (b : UInt8) (hb : Spec.Path.graphic b) : Step s (w.edge a (column 0 b)).1 q := by
  simp [Spec.Path.graphic,UInt8.le_iff_toNat_le] at hb
  have same : UInt8.ofNat (33 + (column 33 b).val) = b := by
    rw [show 33 + (column 33 b).val = b.toNat by simp [column]; omega]
    simp
  have found := (coverage log q a cell).1 (column 33 b) (by simp [column]; omega)
  simpa only [DfaProof.graphicView,same] using found

#print axioms index
#print axioms coverage
#print axioms graphic
end GateStudy.ReverseProof
