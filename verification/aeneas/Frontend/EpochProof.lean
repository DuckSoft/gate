import Frontend.ClosureProof

open Aeneas Aeneas.Std Aeneas.Std.WP GateStudy.ClosureProof
namespace GateStudy.EpochProof

def Bounded (s : Marks) (e : U32) := ∀ v ∈ s.val, v.val ≤ e.val
def Fresh (s : Marks) (e : U32) := ∀ v ∈ s.val, v.val < e.val

theorem advance (s : Marks) (e : U32) (bounded : Bounded s e) :
    closure.next_epoch s e ⦃ p => Fresh p.2 p.1 ∧ p.2.val.length = s.val.length ⦄ := by
  unfold closure.next_epoch
  split
  · apply spec_bind (core.slice.Slice.fill.spec _ _ _ (by change (Result.ok 0#u32) ⦃ v => v = 0#u32 ⦄; simp))
    intro t filled
    simp [Fresh,filled.2]
  · rename_i ne
    have room : e.val + 1 ≤ U32.max := by
      simp [core.num.U32.MAX] at ne
      rw [show U32.rMax = U32.max by simp [U32.rMax,U32.max,U32.numBits]] at ne
      scalar_tac
    step
    unfold Fresh
    intro v mem
    have := bounded v mem
    scalar_tac

/-- All prior closures on this reusable mark buffer. No a priori bound
    on the number of start, byte or end closures is required. -/
inductive Ready (g : Graph) : Marks → U32 → Prop
  | initial {s : Marks} (blank : ∀ v ∈ s.val, v = 0#u32) : Ready g s 0#u32
  | finish {s e t f items a b r u}
      (prior : Ready g s e) (advance : closure.next_epoch s e = .ok (f,t))
      (run : closure.closure g t f items a b = .ok (r,u)) : Ready g u f

variable {g : Graph} {s t : Marks} {e f : U32}

theorem bounded (history : Ready g s e) : Bounded s e := by
  induction history with
  | initial blank =>
    intro v mem
    rw [blank v mem]
  | @finish s e t f items a b r u prior next run ih =>
    have good := advance s e ih
    rw [next,spec_ok] at good
    exact (closure_correct items good.1 run).1.bounded

def Prepared (g : Graph) (t : Marks) (f : U32) :=
  ∃ s e, Ready g s e ∧ closure.next_epoch s e = .ok (f,t)

theorem Prepared.fresh (h : Prepared g t f) : Fresh t f := by
  obtain ⟨s,e,prior,next⟩ := h
  have good := advance s e (bounded prior)
  rw [next,spec_ok] at good
  exact good.1

#print axioms advance
#print axioms bounded
#print axioms Prepared.fresh
end GateStudy.EpochProof
