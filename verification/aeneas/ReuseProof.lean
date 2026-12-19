import IntervalProof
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

#print axioms constant
#print axioms reuse
#print axioms Shared.same
end GateStudy.ReuseProof
