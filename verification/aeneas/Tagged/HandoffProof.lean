import Tagged.IdentityProof
import Tagged.RenderProof

open Aeneas Aeneas.Std Aeneas.Std.WP
open GateStudy.TDFA GateStudy.Spec
namespace GateStudy.HandoffProof

/-- Program zero in a packed cell skips a transfer. The other case
    is shared by a native branch and a packed program dispatch. -/
inductive Command where
  | skip
  | assign (writes : MovesProof.Writes)

def applyCmd (cmd : Command) (bank : Bank) (pos : Nat) : Bank :=
  match cmd with
  | .skip => bank
  | .assign writes => MovesProof.execute writes bank pos

inductive Compiled (e : Edge) : Command → Prop where
  | skip (op : Slice moves.Source) (source : e.moves = op.val.map MovesProof.decode)
      (identity : moves.identity op = .ok true) : Compiled e .skip
  | assign (op : Slice moves.Source) (source : e.moves = op.val.map MovesProof.decode)
      (writes : MovesProof.Writes) (lower : moves.lower MovesProof.traceWrites op [] = .ok writes) :
      Compiled e (.assign writes)

theorem transfer_correct {e : Edge} {cmd : Command} (c : Compiled e cmd)
    (bank : Bank) (pos : Nat) : applyCmd cmd bank pos = transfer e bank pos := by
  cases c with
  | skip op source identity => exact (IdentityProof.identity_correct op identity e source bank pos).symm
  | assign op source writes lower =>
    have facts := MovesProof.lower_correct op
    rw [lower,spec_ok] at facts
    have eq := facts.2.2 e.target pos bank
    cases e
    simp only at source
    subst_vars
    exact eq

/-- A location can represent a native block or a packed row address.
    The same original state may have many locations. -/
structure Code (L : Type) where
  entry : L
  terminal : L → Bool
  exit : L → Row
  next : L → Nat → L
  command : L → Nat → Command

variable {L : Type} {code : Code L} {g h : Machine}

/-- The local obligations on the partition and the decoded dispatch.
    The projection only relates original rows and immediate successors. -/
structure Layout (code : Code L) (g : Machine) where
  base : L → Nat
  root : base code.entry = 0
  output : ∀ l, (code.exit l).winner = (row g (base l)).winner ∧
    (code.exit l).values = (row g (base l)).values
  shortcut : ∀ l, code.terminal l → IdentityProof.Terminal g (base l)
  branch : ∀ l, code.terminal l = false → ∀ k, k < 94 →
    let e := edge g (base l) k
    base (code.next l k) = e.target ∧ Compiled e (code.command l k)

def execute (code : Code L) (l : L) (bank : Bank) (pos : Nat) : Path.Bytes → Output
  | [] => finish (code.exit l) bank pos
  | b :: bs =>
    if code.terminal l then finish (code.exit l) bank (pos + (b :: bs).length)
    else
      let k := b.toNat - 33
      execute code (code.next l k) (applyCmd (code.command l k) bank pos) (pos+1) bs

theorem follows (r : Layout code g) (l : L) (bank : Bank) (pos : Nat)
    (p : Path.Bytes) (graphic : p.all Path.graphic) :
    execute code l bank pos p = runFrom g (r.base l) bank pos p := by
  induction p generalizing l bank pos with
  | nil => simp [execute,runFrom,finish,(r.output l).1,(r.output l).2]
  | cons b bs ih =>
    rw [execute]
    split
    · rename_i yes
      rw [IdentityProof.early g _ (r.shortcut l yes) bank pos _ graphic]
      simp [finish,(r.output l).1,(r.output l).2]
    · rename_i no
      obtain ⟨hb,tail⟩ := Bool.and_eq_true_iff.mp graphic
      have lt : b.toNat - 33 < 94 := by
        simp [Path.graphic,UInt8.le_iff_toNat_le] at hb
        omega
      obtain ⟨jump,cmd⟩ := r.branch l (by simpa using no) _ lt
      simp only [ih _ _ _ tail,runFrom,jump,transfer_correct cmd]


/-- The callback interpretation used for the string emitter produces the
    tuple corresponding to the typed writes used by the interpreter. -/
theorem emitted (op : Slice moves.Source) (writes : MovesProof.Writes)
    (lower : moves.lower MovesProof.traceWrites op [] = .ok writes) :
    spec (moves.lower RenderProof.sink op ("","")) fun out =>
      out = RenderProof.tuple writes := by
  have order := MovesProof.loop_correct MovesProof.traceWrites id (by intros; rfl)
    op [] 0#usize op.val (by simp)
  unfold moves.lower at lower
  dsimp only [id] at order
  rw [lower,spec_ok] at order
  simpa [order] using RenderProof.tuple_correct op

variable {n : Nat} {rules : Routing.Rules n}

theorem selection (build : TaggedProof.Build rules g) (steps : ReductionProof.Reduces g h)
    (r : Layout code h) {p : Path.Bytes} (valid : Path.Canonical p) :
    decode n p.length (execute code code.entry (fun _ => 0) 0 p) =
      some (Routing.select rules p) := by
  rw [follows r _ _ _ _ (Path.canonical_of_success valid).2.2,r.root]
  change decode n p.length (TDFA.run h p) = _
  rw [← steps.preserves valid]
  exact build.select valid

#print axioms transfer_correct
#print axioms emitted
#print axioms follows
#print axioms selection
end GateStudy.HandoffProof
