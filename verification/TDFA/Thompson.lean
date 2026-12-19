import TDFA.Fragment

namespace GateStudy.TDFA.Thompson
open Fragment

/-- Capture instructions are erased for recognition. Atomic relations
    include byte classes, position tests and the identity relation. -/
inductive Expr (X : Type) where
  | atom (r : X)
  | orElse (l r : Expr X)
  | concat (l r : Expr X)
  | star (body : Expr X)

variable {X : Type}

def meaning : Expr (Rel X) → Rel X
  | .atom r => r
  | .orElse l r => alt (meaning l) (meaning r)
  | .concat l r => Fragment.seq (meaning l) (meaning r)
  | .star body => Star (meaning body)

def count : Expr X → Nat
  | .atom _ => 0
  | .orElse l r => count l + count r
  | .concat l r => 1 + count l + count r
  | .star body => 2 + count body

/-- The allocation cursor is the next free node. A loop allocates a
    private header and tail, even when it is an alternative. -/
def emit : Expr (Rel X) → Nat → Nat → Nat → Net Nat X
  | .atom r, a, b, _ => arc a b r
  | .orElse l r, a, b, n => both (emit l a b n) (emit r a b (n+count l))
  | .concat l r, a, b, n => both (emit l a n (n+1)) (emit r n b (n+1+count l))
  | .star body, a, b, n =>
    both (arc a n Eq)
      (both (both (emit body n (n+1) (n+2)) (arc (n+1) n Eq)) (arc n b Eq))

def block (n len : Nat) : Region Nat := fun i => n ≤ i ∧ i < n + len

theorem local_nodes (e : Expr (Rel X)) (a b n : Nat) (s : Region Nat)
    (ha : ¬ s a) (hb : ¬ s b) (inner : ∀ i, block n (count e) i → ¬ s i) :
    Avoid (emit e a b n) s := by
  induction e generalizing a b n with
  | atom => exact away ha hb
  | orElse l r il ir =>
    simp only [block,count] at inner
    exact Avoid.both (il a b n ha hb (by unfold block; intros; apply inner; omega))
      (ir a b (n+count l) ha hb (by unfold block; intros; apply inner; omega))
  | concat l r il ir =>
    simp only [block,count] at inner
    have mid := inner n (by omega)
    exact Avoid.both (il a n (n+1) ha mid (by unfold block; intros; apply inner; omega))
      (ir n b (n+1+count l) mid hb (by unfold block; intros; apply inner; omega))
  | star body ih =>
    simp only [block,count] at inner
    have header := inner n (by omega)
    have tail := inner (n+1) (by omega)
    exact Avoid.both (away ha header) (Avoid.both (Avoid.both
      (ih n (n+1) (n+2) header tail (by unfold block; intros; apply inner; omega))
      (away tail header)) (away header hb))

theorem correct (e : Expr (Rel X)) (a b n : Nat) (ha : a < n) (hb : b < n) :
    Refines (emit e a b n) (arc a b (meaning e)) (block n (count e)) := by
  induction e generalizing a b n with
  | atom r => exact (Refines.refl _).enlarge (by simp [empty])
  | orElse l r il ir =>
    have p := il a b n ha hb
    have q := ir a b (n+count l) (by omega) (by omega)
    have together := p.parallel q (away (by unfold block; omega) (by unfold block; omega))
      (local_nodes _ _ _ _ _ (by unfold block; omega) (by unfold block; omega)
        (by unfold block; intros; omega))
    rw [branch] at together
    exact together.enlarge (by simp only [block,join,count]; intros; omega)
  | concat l r il ir =>
    have p := il a n (n+1) (by omega) (by omega)
    have q := ir n b (n+1+count l) (by omega) (by omega)
    have together := p.parallel q (away (by unfold block; omega) (by unfold block; omega))
      (local_nodes _ _ _ _ _ (by unfold block; omega) (by unfold block; omega)
        (by unfold block; intros; omega))
    exact (together.trans (chain (by omega) (by omega))).enlarge
      (by simp only [block,join,count,one]; intros; omega)
  | star body ih =>
    have p := ih n (n+1) (n+2) (by omega) (by omega)
    have back := p.parallel (Refines.refl (arc (n+1) n Eq))
      (away (by unfold block; omega) (by unfold block; omega)) (avoid_empty _)
    have cycle := back.trans (chain (by omega) (by omega))
    rw [seq_id] at cycle
    have leave := cycle.parallel (Refines.refl (arc n b Eq))
      (away (by simp [join,block,empty,one] <;> omega) (by simp [join,block,empty,one] <;> omega))
      (avoid_empty _)
    have entry := (Refines.refl (arc a n (Eq : Rel X))).parallel leave (avoid_empty _)
      (away (by simp [join,block,empty,one] <;> omega) (by simp [join,block,empty,one] <;> omega))
    exact (entry.trans (loop (by omega) (by omega))).enlarge
      (by simp [block,join,count,one,empty]; intros; omega)

end GateStudy.TDFA.Thompson
