import Tagged.PackedProof
import Shared.RangeProof

open Aeneas Aeneas.Std
open GateStudy.TDFA GateStudy.Spec GateStudy.HandoffProof
namespace GateStudy.NativeProof

/-- A native match arm keeps its original keys and the pattern text
    emitted by the extracted Rust grouping loop. -/
structure Arm (L : Type) where
  keys : Slice Usize
  before : String
  text : String
  nonempty : keys.val ≠ []
  action : L × Command
  bounded : ∀ b ∈ keys.val, b.val < Usize.max
  emitted : selectors.ranges.lower ModuleProof.buffer before keys = .ok (before ++ text)

variable {L : Type}

def labels (a : Arm L) := a.keys.val.map UScalar.val

theorem pieces (ps : List RangeProof.Piece) :
    ps.length ≤ (RangeProof.spell ps).length + 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil => simp
    | cons q qs =>
      rw [RangeProof.spell]
      simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,String.length_append,
        List.length_cons,show "|".length = 1 from rfl] at *
      omega

def Arm.pattern (a : Arm L) : List Nat :=
  match RangeProof.read (a.text.length + 1) (a.text.toList ++ ['=']) with
  | some (keys,['=']) => keys
  | _ => []

theorem Arm.expand (a : Arm L) : a.pattern = labels a := by
  obtain ⟨ps,run,valid,_,complete⟩ := RangeProof.ranges_correct a.keys a.before a.bounded
  rw [a.emitted] at run
  have eq : a.text = RangeProof.spell ps := by simpa using run
  have ne : ps ≠ [] := by intro h; simp [h,a.nonempty] at complete
  unfold Arm.pattern
  rw [eq, RangeProof.parse ps valid ne _ (pieces ps) '=' [] (Or.inr rfl)]
  exact complete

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
