import Frontend.BitProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.TableProof GateStudy.ClosureProof
namespace GateStudy.MaskProof

variable {S : Type} {test : core.ops.function.Fn S U8 Bool} {s : S}
    {matchesByte : Nat → Prop}

theorem accepts_bit (m : U128) (b : Fin 128) :
    accepts (mask b) (.Bytes m) = true ↔ m.val.testBit b.val = true := by
  simp only [accepts,mask,UScalar.ofNatCore_val_eq,Nat.and_two_pow]
  cases m.val.testBit b.val <;> simp

def Scanned (matchesByte : Nat → Prop) (bits : U128) (i : U8) :=
  ∀ j, bits.val.testBit j = true ↔ j < i.val ∧ matchesByte j

private theorem inc {i j : U8}
    (h : (i + 1#u8 : Result U8) = .ok j) : j.val = i.val + 1 := by
  change UScalar.add i 1#u8 = Result.ok j at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst j
  simp

private theorem loop {bits out : U128} {i : U8}
    (spec : ∀ b yes, test.call s b = .ok yes → (yes = true ↔ matchesByte b.val))
    (inv : Scanned matchesByte bits i) (bound : i.val ≤ 128)
    (run : closure.class_mask_loop test s bits i = .ok out) :
    Scanned matchesByte out 128#u8 := by
  rw [closure.class_mask_loop.eq_def] at run
  split at run
  · rename_i lt
    have small : i.val < 128 := by scalar_tac
    obtain ⟨yes,call,run⟩ := bind_inv run
    obtain ⟨more,write,run⟩ := bind_inv run
    obtain ⟨next,add,run⟩ := bind_inv run
    have equal := spec _ _ call
    have succ := inc add
    refine loop spec (i := next) ?_ (by omega) run
    intro j
    cases yes with
    | false =>
      simp at equal write
      subst more
      rw [inv,succ]
      grind
    | true =>
      obtain ⟨m,one,h⟩ := bind_inv write
      have bit := BitProof.bit i
      rw [one,WP.spec_ok] at bit
      simp [small] at bit
      simp at equal h
      subst more
      rw [UScalar.val_or,bit,Nat.testBit_or,Bool.or_eq_true,inv,Nat.testBit_two_pow,succ]
      grind
  · rename_i stop
    have eq : i = 128#u8 := by scalar_tac
    simp at run
    subst out i
    exact inv
termination_by 128-i.val
decreasing_by omega

theorem class_mask {bits : U128}
    (spec : ∀ b yes, test.call s b = .ok yes → (yes = true ↔ matchesByte b.val))
    (run : closure.class_mask test s = .ok bits) (b : Fin 128) :
    accepts (mask b) (.Bytes bits) = true ↔ matchesByte b.val := by
  unfold closure.class_mask at run
  have done := loop spec (by simp [Scanned]) (by simp) run
  rw [accepts_bit,done]
  simp

#print axioms GateStudy.MaskProof.class_mask
end GateStudy.MaskProof
