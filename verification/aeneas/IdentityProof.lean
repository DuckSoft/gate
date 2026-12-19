import ReductionProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.TDFA GateStudy.Spec
namespace GateStudy.IdentityProof

private theorem same (op : Slice moves.Source) (j : Usize) (xs : List moves.Source)
    (tail : op.val.drop j.val = xs) (run : moves.identity_loop op j = .ok true) :
    ∀ i x, xs[i]? = some x → MovesProof.decode x = .old (j.val+i) := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [moves.identity_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    cases x with
    | Boundary | Unset => simp at run
    | Old slot =>
      by_cases eq : slot = j
      · subst slot
        simp only [bind_ok,ite_true] at run
        intro i v hv
        cases i with
        | zero =>
          simp at hv
          subst v
          simp [MovesProof.decode]
        | succ i =>
          have e := ih k rest run i v (by simpa using hv)
          rw [e,next_inv inc]
          congr 1
          omega
      · simp [eq] at run

theorem identity_correct (op : Slice moves.Source) (run : moves.identity op = .ok true)
    (e : Edge) (layout : e.moves = op.val.map MovesProof.decode)
    (bank : Bank) (pos : Nat) : transfer e bank pos = bank := by
  funext i
  have h := same op 0#usize op.val (by simp) run
  cases cell : op.val[i]? with
  | none => simp [transfer,move,layout,cell,TDFA.read]
  | some x =>
    have old := h i x cell
    simp [transfer,move,layout,cell,old,TDFA.read]

/-- Unlike an edge-free row, a concrete terminal has 94 self edges.
    Their register programs may be nonempty. -/
def Terminal (g : Machine) (q : Nat) : Prop :=
  ∀ k, k < 94 →
    let e := edge g q k
    e.target = q ∧ ∃ op : Slice moves.Source,
      e.moves = op.val.map MovesProof.decode ∧ moves.identity op = .ok true

theorem early (g : Machine) (q : Nat) (last : Terminal g q) (bank : Bank)
    (pos : Nat) (suffix : Path.Bytes) (valid : suffix.all Path.graphic) :
    runFrom g q bank pos suffix = finish (row g q) bank (pos + suffix.length) := by
  induction suffix generalizing pos with
  | nil => simp [runFrom]
  | cons b bs ih =>
    obtain ⟨hb,tail⟩ := Bool.and_eq_true_iff.mp valid
    have lt : b.toNat - 33 < 94 := by
      simp [Path.graphic,UInt8.le_iff_toNat_le] at hb
      omega
    obtain ⟨target,op,layout,pass⟩ := last _ lt
    rw [runFrom,target,identity_correct op pass _ layout,ih _ tail]
    simp [Nat.add_assoc,Nat.add_comm 1]

/-- A nonidentity transfer into a terminal still executes, including
    when the terminal is reached at the last byte of the path. -/
theorem enter (g : Machine) (q : Nat) (bank : Bank) (pos : Nat)
    (b : UInt8) (suffix : Path.Bytes) (valid : suffix.all Path.graphic)
    (last : Terminal g (edge g q (b.toNat - 33)).target) :
    let e := edge g q (b.toNat - 33)
    runFrom g q bank pos (b :: suffix) =
      finish (row g e.target) (transfer e bank pos) (pos + (b :: suffix).length) := by
  rw [runFrom,early _ _ last _ _ _ valid]
  simp [Nat.add_assoc,Nat.add_comm 1]

#print axioms identity_correct
#print axioms early
#print axioms enter
end GateStudy.IdentityProof
