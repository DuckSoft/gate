/- A Thompson fragment denotes a constraint on sets of reachable input
   positions at its vertices. Eliminating a private vertex corresponds to
   existentially quantifying its set, preserving all external observations. -/
namespace GateStudy.TDFA.Fragment

abbrev Rel (X : Type) := X → X → Prop
abbrev Label (V X : Type) := V → X → Prop
abbrev Net (V X : Type) := Label V X → Prop
abbrev Region (V : Type) := V → Prop

variable {V X : Type}

def arc (a b : V) (r : Rel X) : Net V X :=
  fun p => ∀ x y, p a x → r x y → p b y

def both (g h : Net V X) : Net V X := fun p => g p ∧ h p
def join (s t : Region V) : Region V := fun v => s v ∨ t v
def one (a : V) : Region V := fun v => v = a
def empty : Region V := fun _ => False
def Same (s : Region V) (p q : Label V X) := ∀ v, ¬ s v → p v = q v
def Avoid (g : Net V X) (s : Region V) := ∀ p q, Same s p q → g p → g q

/-- Summary edges are entailed by the emitted graph. Conversely, any
    labelling satisfying the summary can be extended over its private nodes. -/
structure Refines (g h : Net V X) (s : Region V) : Prop where
  project : ∀ p, g p → h p
  extend : ∀ p, h p → ∃ q, Same s p q ∧ g q

variable {g h k u : Net V X} {s t : Region V} {a b c : V} {r l : Rel X}

theorem away (ha : ¬ s a) (hb : ¬ s b) : Avoid (arc a b r) s := by
  intro p q eq hp
  unfold arc
  rw [← eq a ha,← eq b hb]
  exact hp

theorem Avoid.both (hg : Avoid g s) (hh : Avoid h s) : Avoid (both g h) s :=
  fun p q eq ok => ⟨hg p q eq ok.1,hh p q eq ok.2⟩

theorem Refines.refl (g : Net V X) : Refines g g empty :=
  ⟨fun _ h => h,fun p h => ⟨p,fun _ _ => rfl,h⟩⟩

theorem Refines.trans (x : Refines g h s) (y : Refines h k t) :
    Refines g k (join s t) := by
  refine ⟨fun p h => y.project p (x.project p h),?_⟩
  intro p ok
  obtain ⟨q,first,hq⟩ := y.extend p ok
  obtain ⟨z,second,hz⟩ := x.extend q hq
  exact ⟨z,fun v out => (first v (fun ht => out (.inr ht))).trans
    (second v (fun hs => out (.inl hs))),hz⟩

theorem Refines.parallel (x : Refines g h s) (y : Refines k u t)
    (external : Avoid u s) (privateLeft : Avoid g t) :
    Refines (both g k) (both h u) (join s t) := by
  refine ⟨fun p ok => ⟨x.project p ok.1,y.project p ok.2⟩,?_⟩
  intro p ok
  obtain ⟨q,first,hq⟩ := x.extend p ok.1
  obtain ⟨z,second,hz⟩ := y.extend q (external p q first ok.2)
  exact ⟨z,fun v out => (first v (fun hs => out (.inl hs))).trans
    (second v (fun ht => out (.inr ht))),privateLeft q z second hq,hz⟩

def seq (r l : Rel X) : Rel X := fun x z => ∃ y, r x y ∧ l y z

theorem chain (left : b ≠ a) (right : b ≠ c) :
    Refines (both (arc a b r) (arc b c l)) (arc a c (seq r l)) (one b) := by
  classical
  constructor
  · rintro p ⟨pre,post⟩ x z hx ⟨y,i,j⟩
    exact post y z (pre x y hx i) j
  · intro p ok
    let q : Label V X := fun v => if v = b then fun y => ∃ x, p a x ∧ r x y else p v
    refine ⟨q,fun v out => by simp [q,show v ≠ b from out],?_,?_⟩
    · simp only [arc,q,Ne.symm left,↓reduceIte]
      exact fun x y hx h => ⟨x,hx,h⟩
    · simp only [arc,q,Ne.symm right,↓reduceIte]
      rintro y z ⟨x,hx,i⟩ j
      exact ok x z hx ⟨y,i,j⟩

def alt (r l : Rel X) : Rel X := fun x y => r x y ∨ l x y

theorem branch :
    both (arc a b r) (arc a b l) = arc a b (alt r l) := by
  funext p
  apply propext
  exact ⟨fun h x y hx e => e.elim (h.1 x y hx) (h.2 x y hx),
    fun h => ⟨fun x y hx e => h x y hx (.inl e),fun x y hx e => h x y hx (.inr e)⟩⟩

inductive Star (r : Rel X) (x : X) : X → Prop where
  | zero : Star r x x
  | more {y z} : Star r x y → r y z → Star r x z

/-- The entry and exit edges are epsilon. Reaching the header means
    exactly that some finite number of iterations has completed. -/
theorem loop (left : b ≠ a) (right : b ≠ c) :
    Refines (both (arc a b Eq) (both (arc b b r) (arc b c Eq)))
      (arc a c (Star r)) (one b) := by
  classical
  constructor
  · rintro p ⟨enter,again,leave⟩ x y hx steps
    apply leave y y _ rfl
    induction steps with
    | zero => exact enter _ _ hx rfl
    | more _ last ih => exact again _ _ ih last
  · intro p ok
    let q : Label V X := fun v => if v = b then fun y => ∃ x, p a x ∧ Star r x y else p v
    refine ⟨q,fun v out => by simp [q,show v ≠ b from out],?_,?_,?_⟩
    · rintro x _ hx rfl
      simp only [q,Ne.symm left,↓reduceIte] at *
      exact ⟨x,hx,.zero⟩
    · simp only [arc,q,↓reduceIte]
      rintro y z ⟨x,hx,steps⟩ last
      exact ⟨x,hx,.more steps last⟩
    · simp only [arc,q,Ne.symm right,↓reduceIte]
      rintro y _ ⟨x,hx,steps⟩ rfl
      exact ok x y hx steps

theorem seq_id (r : Rel X) : seq r Eq = r := by
  funext x y
  simp [seq]

theorem Refines.enlarge (x : Refines g h s) (le : ∀ i, s i → t i) :
    Refines g h t := by
  refine ⟨x.project,?_⟩
  intro p ok
  obtain ⟨q,same,hq⟩ := x.extend p ok
  exact ⟨q,fun i hi => same i (mt (le i) hi),hq⟩

theorem avoid_empty (g : Net V X) : Avoid g empty := by
  intro p q same hp
  rwa [← show p = q from funext (fun i => same i (by simp [empty]))]

end GateStudy.TDFA.Fragment
