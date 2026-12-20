import Tagged.PackedRows
import Tagged.GroupProof
open Aeneas Aeneas.Std
open GateStudy.TDFA GateStudy.Spec GateStudy.HandoffProof
namespace GateStudy.NativeProof

variable {L : Type}
variable {t : PackedProof.Table} {code : Code L}

/-- The prefix product can hand a request off at any byte boundary.
    The table need only cover locations reachable in table mode. -/
structure Mixed (code : Code L) (t : PackedProof.Table) where
  rows : PackedRows.Rows code t
  table : L → Bool
  domain : ∀ l, table l = true ↔ (PackedRows.packing rows).isTable l
  block : L → Block L
  key : L → Nat → Nat × Nat
  render : L → Nat × Nat → L × Command
  groups : ∀ l, table l = false → code.terminal l = false →
    GroupProof.Grouped 33 94 (block l) id (key l) (render l)
  action : ∀ l, table l = false → code.terminal l = false → ∀ b, Path.graphic b →
    let k := b.toNat - 33
    render l (key l b.toNat) = (code.next l k,code.command l k)

abbrev Mixed.pack (a : Mixed code t) := PackedRows.packing a.rows

theorem Mixed.choice (a : Mixed code t) (l : L)
    (mode : a.table l = false) (last : code.terminal l = false) (b : UInt8)
    (graphic : Path.graphic b) :
    choose b.toNat (a.block l).fallback (a.block l).arms =
      (code.next l (b.toNat - 33),code.command l (b.toNat - 33)) := by
  have e := a.action l mode last b graphic
  simp [Path.graphic,UInt8.le_iff_toNat_le] at graphic
  exact ((a.groups l mode last).choose_correct b.toNat (by omega) (by omega)).trans e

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
        simp [execute,last,a.choice l mode last b hb,
          ih _ _ _ tail]

variable {n : Nat} {rules : Routing.Rules n} {g h : Machine}

theorem selection (build : TaggedProof.Build rules g) (steps : ReductionProof.Reduces g h)
    (layout : Layout code h) (a : Mixed code t) {p : Path.Bytes} (valid : Path.Canonical p) :
    (run a code.entry (fun _ => 0) 0 p).bind (decode n p.length) =
      some (Routing.select rules p) := by
  rw [mixed _ _ _ _ _ (Path.canonical_of_success valid).2.2]
  exact HandoffProof.selection build steps layout valid

#print axioms Mixed.choice
#print axioms mixed
#print axioms selection
end GateStudy.NativeProof
