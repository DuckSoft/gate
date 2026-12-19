import TDFA.Thompson

namespace GateStudy.TDFA.Predicate
open Fragment Thompson

variable {X : Type} {g : Net Nat X} {r : Rel X} {a b n : Nat}

/-- Any number of prefix bytes may be skipped at the shared root.
    Once a predicate has matched the suffix can be consumed at its end. -/
def surround (advance : Rel X) (a b : Nat) (inner : Net Nat X) : Net Nat X :=
  both (arc a a advance) (both inner (arc b b advance))

def Search (advance r : Rel X) (x y : X) :=
  ∃ i j, Star advance x i ∧ r i j ∧ Star advance j y

def Can (g : Net Nat X) (a b : Nat) (x y : X) :=
  ∀ p, g p → p a x → p b y

theorem travel {p : Label Nat X} (closed : arc a a r p) {x y : X}
    (h : Star r x y) (mem : p a x) : p a y := by
  induction h with
  | zero => exact mem
  | more _ last ih => exact closed _ _ ih last

/-- Other rules may read the shared root and reach any outside node.
    Their edges cannot enter this predicate or modify the root. -/
def Outside (a b : Nat) (s : Region Nat) (v : Nat) := v ≠ a ∧ v ≠ b ∧ ¬ s v

structure Isolated (g : Net Nat X) (a b : Nat) (s : Region Nat) (localNet : Net Nat X) : Prop where
  included : ∀ p, g p → localNet p
  closed : ∀ p, localNet p → (∀ v, Outside a b s v → ∀ x, p v x) → g p

theorem correct (body : Expr (Rel X)) (advance : Rel X) (ha : a < n) (hb : b < n)
    (ne : a ≠ b)
    (edges : Isolated g a b (block n (count body))
      (surround advance a b (emit body a b n))) (x y : X) :
    Can g a b x y ↔ Search advance (meaning body) x y := by
  classical
  have proof := Thompson.correct body a b n ha hb
  constructor
  · intro can
    let p : Label Nat X := fun v =>
      if v = a then Star advance x else if v = b then Search advance (meaning body) x
      else fun _ => True
    have start : p a = Star advance x := by simp [p]
    have stop : p b = Search advance (meaning body) x := by simp [p,Ne.symm ne]
    have summary : arc a b (meaning body) p := by
      unfold arc
      rw [start,stop]
      exact fun i j prev step => ⟨i,j,prev,step,.zero⟩
    obtain ⟨q,same,net⟩ := proof.extend p summary
    have root := (same a (by unfold block; omega)).symm.trans start
    have endNode := (same b (by unfold block; omega)).symm.trans stop
    have all : g q := by
      apply edges.closed
      · refine ⟨?_,net,?_⟩
        · unfold arc
          rw [root]
          exact fun _ _ prev step => .more prev step
        · unfold arc
          rw [endNode]
          rintro _ _ ⟨i,j,pre,mid,post⟩ step
          exact ⟨i,j,pre,mid,.more post step⟩
      · rintro v ⟨left,right,outside⟩ z
        rw [← same v outside]
        simp [p,left,right]
    rw [← endNode]
    exact can q all (by rw [root]; exact .zero)
  · rintro ⟨i,j,pre,mid,post⟩ p closed initial
    obtain ⟨skip,inner,keep⟩ := edges.included p closed
    exact travel keep post (proof.project p inner i j (travel skip pre initial) mid)

end GateStudy.TDFA.Predicate
