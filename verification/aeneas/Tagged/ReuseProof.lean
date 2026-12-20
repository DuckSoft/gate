import Tagged.DenseProof
import TDFA.Inspect

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.TDFA GateStudy.TDFA.Ordered
open GateStudy.IntervalProof

namespace GateStudy.ReuseProof

/-- The end of a shared window may shrink after every test, but
    every call tests the same representative byte. -/
inductive Tested (final : Window) (lo hi : UInt8) : Prop where
  | before (left : hi.toNat < final.start.val)
  | after (right : final.end.val ≤ lo.toNat)
  | candidate (a b : Window) (lower upper : U8) (answer : Bool)
      (left : lower.val = lo.toNat) (right : upper.val = hi.toNat)
      (ordered : lower.val ≤ upper.val) (eligible : a.start.val ≤ upper.val)
      (room : a.start.val < a.end.val)
      (run : interval.restrict a lower upper = .ok (answer,b))
      (retained : Narrows b final)

  | dense {S E : Type} (test : core.ops.function.FnMut S U8 (core.result.Result Bool E))
      (state : S) (a b : Window) (room : a.start.val < a.end.val)
      (target : Nat → Option Nat)
      (spec : ∀ s i y t, test.call_mut s i = .ok (.Ok y,t) →
        (y = true ↔ target i.val = target a.start.val))
      (run : interval.dense test a state = .ok (.Ok (),b))
      (retained : Narrows b final)
      (leftChange : 0 < lo.toNat → target (lo.toNat - 1) ≠ target lo.toNat)
      (rightChange : hi.toNat < 255 → target hi.toNat ≠ target (hi.toNat + 1))

theorem constant {final : Window} {lo hi a b : UInt8} (test : Tested final lo hi)
    (first : Covers final a.toNat) (second : Covers final b.toNat) :
    (lo ≤ a ∧ a ≤ hi) ↔ (lo ≤ b ∧ b ≤ hi) := by
  simp only [UInt8.le_iff_toNat_le]
  unfold Covers at first second
  cases test with
  | before => omega
  | after => omega
  | candidate x y l h hit left right ordered eligible room run retained =>
    have same := (sparse ordered room eligible run).2
    obtain ⟨start,_,bound⟩ := retained
    rw [start] at first second
    obtain ⟨ha,ea⟩ := same a.toNat (by unfold Covers; omega)
    obtain ⟨hb,eb⟩ := same b.toNat (by unfold Covers; omega)
    rw [← left,← right,← ea,← eb]
    simp [ha,hb]

  | dense test state x y room target spec run retained leftChange rightChange =>
    obtain ⟨⟨start,_,_⟩,uniform,_⟩ :=
      DenseProof.longest test (fun i => target i = target x.start.val) spec x y state room rfl run
    obtain ⟨left,_,bound⟩ := retained
    have h : ∀ j, Covers final j → j < 256 →
        ((lo.toNat ≤ x.start.val ∧ x.start.val ≤ hi.toNat) ↔
         (lo.toNat ≤ j ∧ j ≤ hi.toNat)) := by
      intro j hj lt
      unfold Covers at hj
      rw [left,start] at hj
      have const : ∀ k, x.start.val ≤ k → k ≤ j → target k = target x.start.val := by
        intro k hk endk
        apply uniform
        unfold Covers
        rw [start]
        omega
      constructor
      · rintro ⟨l,r⟩
        refine ⟨by omega,?_⟩
        by_contra! over
        exact rightChange (by omega) ((const _ r (by omega)).trans
          (const (hi.toNat + 1) (by omega) (by omega)).symm)
      · rintro ⟨l,r⟩
        refine ⟨?_,by omega⟩
        by_contra! under
        exact leftChange (by omega) ((const (lo.toNat - 1) (by omega) (by omega)).trans
          (const _ (by omega) l).symm)
    exact (h _ first a.toNat_lt).symm.trans (h _ second b.toNat_lt)

/-- After partitioning a sorted, disjoint transition list the first
    remaining range is the only one that needs a call to restrict. -/
theorem partition {a b final : Window} {lo hi : U8} {hit : Bool}
    (before after : List (UInt8 × UInt8))
    (past : ∀ p ∈ before, p.2.toNat < a.start.val)
    (future : ∀ p ∈ after, hi.val < p.1.toNat)
    (ordered : lo.val ≤ hi.val) (eligible : a.start.val ≤ hi.val)
    (room : a.start.val < a.end.val)
    (run : interval.restrict a lo hi = .ok (hit,b)) (retained : Narrows b final) :
    ∀ p ∈ before ++ (UInt8.ofNat lo.val,UInt8.ofNat hi.val)::after, Tested final p.1 p.2 := by
  intro p mem
  have first := retained.1
  have h := sparse ordered room eligible run
  rw [h.1.1] at first
  simp only [List.mem_append,List.mem_cons] at mem
  rcases mem with early | rfl | late
  · exact .before (first.symm ▸ past p early)
  · exact .candidate a b lo hi hit (by simp) (by simp)
      ordered eligible room run retained
  · have high := future p late
    have stop := retained.2.2
    have short : b.end.val ≤ hi.val + 1 := by
      by_contra! no
      have bad := (h.2 (hi.val + 1) (by unfold Covers; rw [h.1.1]; omega)).1
      omega
    exact .after (by omega)

/-- A single representative search suffices for every byte that the
    Rust route scan ultimately fills. The control trace is needed only
    at the representative. -/
theorem reuse (r : Regex.Program) {w : Nat} (slots : Fin w → Nat)
    (anchored start : Bool) (f : Frontier (PC r) (Sources w))
    (a : Window) (room : a.start.val < a.end.val)
    (next : Slice Usize) (last : Usize) (run : interval.route_end a next = .ok last)
    (first : UInt8) (atStart : first.toNat = a.start.val)
    (visited : ∀ q ∈ Stack.visited r slots anchored start f first,
      ∀ lo hi dst, r.code q = .byte lo hi dst → Tested a lo hi)
    (b : UInt8) (left : first ≤ b) (right : b.toNat < last.val) :
    next.val[b.toNat]? = next.val[first.toNat]? ∧
    Stack.execute r slots anchored start (some b) f =
      Stack.execute r slots anchored start (some first) f := by
  obtain ⟨_,limit,route⟩ := route_end a next last room run
  rw [UInt8.le_iff_toNat_le] at left
  refine ⟨by rw [atStart]; exact route _ (by omega) right,?_⟩
  apply Stack.reuse
  intro q mem lo hi dst op
  exact constant (visited q mem lo hi dst op) (by unfold Covers; omega) (by unfold Covers; omega)

/-- Justify reuse of the representative's transfer on an individual
    byte. The representative itself requires no sharing assumption. -/
inductive Shared (r : Regex.Program) {w : Nat} (slots : Fin w → Nat)
    (anchored start : Bool) (f : Frontier (PC r) (Sources w)) (first : UInt8) : UInt8 → Prop where
  | self : Shared r slots anchored start f first first
  | range (a : Window) (room : a.start.val < a.end.val)
      (next : Slice Usize) (last : Usize) (run : interval.route_end a next = .ok last)
      (atStart : first.toNat = a.start.val)
      (visited : ∀ q ∈ Stack.visited r slots anchored start f first,
        ∀ lo hi dst, r.code q = .byte lo hi dst → Tested a lo hi)
      (b : UInt8) (left : first ≤ b) (right : b.toNat < last.val) :
      Shared r slots anchored start f first b

theorem Shared.same {r : Regex.Program} {w : Nat} {slots : Fin w → Nat}
    {anchored start : Bool} {f : Frontier (PC r) (Sources w)} {first b : UInt8}
    (h : Shared r slots anchored start f first b) :
    Stack.execute r slots anchored start (some b) f =
      Stack.execute r slots anchored start (some first) f := by
  cases h with
  | self => rfl
  | range a room next last run pos visited b left right =>
    exact (reuse r slots anchored start f a room next last run first pos visited b left right).2

#print axioms partition
#print axioms constant
#print axioms reuse
#print axioms Shared.same
end GateStudy.ReuseProof
