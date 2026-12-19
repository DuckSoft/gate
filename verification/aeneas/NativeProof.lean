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
  apart : arms.Pairwise (fun a c => ∀ k ∈ labels a, k ∉ labels c)

variable {t : PackedProof.Table} {code : Code L}

/-- The prefix product can hand a request off at any byte boundary.
    The table need only cover locations reachable in table mode. -/
structure Mixed (code : Code L) (t : PackedProof.Table) where
  pack : PackedProof.Packing code t
  table : L → Bool
  domain : ∀ l, table l = true ↔ pack.isTable l
  block : L → Block L
  checked : ∀ l, table l = false → code.terminal l = false → ∀ b, Path.graphic b →
    let k := b.toNat - 33
    fill b.toNat (block l).fallback (block l).arms = (code.next l k,code.command l k)

def run (a : Mixed code t) (l : L) (bank : Bank) (pos : Nat) :
    Path.Bytes → Option Output
  | [] => if a.table l then PackedProof.run t (a.pack.address l) bank pos []
          else some (finish (code.exit l) bank pos)
  | b :: bs =>
    if a.table l then PackedProof.run t (a.pack.address l) bank pos (b :: bs)
    else if code.terminal l then some (finish (code.exit l) bank (pos + (b :: bs).length))
    else
      let arm := choose b.toNat (a.block l).fallback (a.block l).arms
      run a arm.1 (applyCmd arm.2 bank pos) (pos+1) bs

theorem mixed (a : Mixed code t) (l : L) (bank : Bank) (pos : Nat)
    (p : Path.Bytes) (valid : p.all Path.graphic) :
    run a l bank pos p = some (execute code l bank pos p) := by
  induction p generalizing l pos bank with
  | nil =>
    rw [run]
    split
    · exact PackedProof.suffix _ _ ((a.domain l).mp (by assumption)) _ _ _ valid
    · rfl
  | cons b bs ih =>
    rw [run]
    cases mode : a.table l with
    | true => exact PackedProof.suffix _ _ ((a.domain l).mp mode) _ _ _ valid
    | false =>
      obtain ⟨hb,tail⟩ := Bool.and_eq_true_iff.mp valid
      cases last : code.terminal l with
      | true => simp [execute,last]
      | false =>
        simp [execute,last,disjoint _ _ _ (a.block l).apart,a.checked l mode last b hb,
          ih _ _ _ tail]

variable {n : Nat} {rules : Routing.Rules n} {g h : Machine}

theorem selection (build : TaggedProof.Build rules g) (steps : ReductionProof.Reduces g h)
    (layout : Layout code h) (a : Mixed code t) {p : Path.Bytes} (valid : Path.Canonical p) :
    (run a code.entry (fun _ => 0) 0 p).bind (decode n p.length) =
      some (Routing.select rules p) := by
  rw [mixed _ _ _ _ _ (Path.canonical_of_success valid).2.2]
  exact HandoffProof.selection build steps layout valid

#print axioms disjoint
#print axioms mixed
#print axioms selection
end GateStudy.NativeProof
