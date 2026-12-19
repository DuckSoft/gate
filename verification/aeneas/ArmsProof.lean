import PackedProof
import RangeProof

open Aeneas Aeneas.Std
open GateStudy.TDFA GateStudy.Spec GateStudy.HandoffProof
namespace GateStudy.NativeProof

/-- A native match arm keeps its original keys and the expanded pattern
    emitted by the extracted Rust grouping loop. -/
structure Arm (L : Type) where
  keys : Slice Usize
  pattern : List Nat
  action : L × Command
  bounded : ∀ b ∈ keys.val, b.val < Usize.max
  emitted : ranges.lower RangeProof.writer keys [] = .ok pattern

variable {L : Type}

def labels (a : Arm L) := a.keys.val.map UScalar.val

theorem Arm.expand (a : Arm L) : a.pattern = labels a := by
  have h := RangeProof.ranges_correct a.keys [] a.bounded
  rw [a.emitted] at h
  simpa [labels] using h

/-- The checker populates an array in order. Matching Rust patterns
    chooses the first applicable arm. -/
def fill (b : Nat) (initial : L × Command) : List (Arm L) → L × Command
  | [] => initial
  | a :: rest => fill b (if b ∈ labels a then a.action else initial) rest

def choose (b : Nat) (fallback : L × Command) : List (Arm L) → L × Command
  | [] => fallback
  | a :: rest => if b ∈ a.pattern then a.action else choose b fallback rest

private theorem untouched (b : Nat) (initial : L × Command) (arms : List (Arm L))
    (none : ∀ a ∈ arms, b ∉ labels a) : fill b initial arms = initial := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨miss,more⟩ := List.forall_mem_cons.mp none
    simp [fill,miss,ih more]

theorem disjoint (b : Nat) (initial : L × Command) (arms : List (Arm L))
    (apart : arms.Pairwise (fun a c => ∀ k ∈ labels a, k ∉ labels c)) :
    choose b initial arms = fill b initial arms := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨miss,more⟩ := List.pairwise_cons.mp apart
    rw [choose,fill,a.expand]
    by_cases hit : b ∈ labels a
    · simp [hit,untouched b a.action rest (fun c hc => miss c hc b hit)]
    · simp [hit,ih more]

structure Block (L : Type) where
  arms : List (Arm L)
  fallback : L × Command

#print axioms disjoint
end GateStudy.NativeProof
