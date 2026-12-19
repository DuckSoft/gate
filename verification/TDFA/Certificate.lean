import TDFA.Machine

/- An untrusted producer supplies pairs of control states and just the
   register equalities needed at each pair. Verify a forward simulation
   locally, without trusting state IDs, representatives or a fixed point. -/
namespace GateStudy.TDFA
open GateStudy.Spec.Path

-- none means the constant zero. Boundary is deliberately not a stored cell.
abbrev Cell := Option Nat
abbrev Equations := List (Cell × Cell)

structure Frame where
  left : Nat
  right : Nat
  eqs : Equations
  next : Array Nat
  deriving Inhabited

abbrev Certificate := Array Frame

def frame (c : Certificate) (i : Nat) : Frame := c[i]?.getD default

def cell : Cell → Source
  | none => .unset
  | some i => .old i

def pull (e : Edge) : Cell → Source
  | none => .unset
  | some i => move e i

def entails (eqs : Equations) (x y : Source) : Bool :=
  decide (x = .unset ∧ y = .unset) || decide (x = .boundary ∧ y = .boundary) ||
  eqs.any (fun p => decide (x = cell p.1 ∧ y = cell p.2))

def answers (eqs : Equations) : List Source → List Source → Bool
  | [], [] => true
  | x :: xs, y :: ys => entails eqs x y && answers eqs xs ys
  | _, _ => false

def closes (eqs : Equations) (a b : Edge) (dest : Frame) : Bool :=
  a.target == dest.left && b.target == dest.right &&
    dest.eqs.all (fun p => entails eqs (pull a p.1) (pull b p.2))

def validFrame (g h : Machine) (c : Certificate) (f : Frame) : Bool :=
  let a := row g f.left
  let b := row h f.right
  f.left < g.size && f.right < h.size && f.next.size == width &&
    f.eqs.all (fun p => fits a.count (cell p.1) && fits b.count (cell p.2)) &&
    a.winner == b.winner && answers f.eqs a.values b.values &&
    (List.range width).all fun i =>
      let j := f.next[i]?.getD c.size
      j < c.size && closes f.eqs (edge g f.left i) (edge h f.right i) (frame c j)

def accepts (groups : Array Nat) (g h : Machine) (c : Certificate) : Bool :=
  wellFormed groups g && wellFormed groups h && 0 < c.size &&
  (frame c 0).left == 0 && (frame c 0).right == 0 && c.toList.all (validFrame g h c)

def Holds (eqs : Equations) (a b : Bank) : Prop :=
  ∀ p ∈ eqs, read a 0 (cell p.1) = read b 0 (cell p.2)

variable {eqs : Equations} {a b : Bank}

private theorem read_cell (a : Bank) (pos : Nat) (i : Cell) :
    read a pos (cell i) = read a 0 (cell i) := by
  cases i <;> rfl

theorem entails_sound (holds : Holds eqs a b) {x y : Source}
    (ok : entails eqs x y) (pos : Nat) : read a pos x = read b pos y := by
  simp only [entails, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  rcases ok with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨p, mem, rfl, rfl⟩)
  · rfl
  · rfl
  · rw [read_cell a, read_cell b]
    exact holds p mem

private theorem answers_sound (holds : Holds eqs a b) {xs ys : List Source}
    (ok : answers eqs xs ys) (pos : Nat) : xs.map (read a pos) = ys.map (read b pos) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [answers]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
      simp only [List.map_cons, entails_sound holds head pos, ih tail]

theorem pull_sound (a : Bank) (pos : Nat) (e : Edge) (i : Cell) :
    read (transfer e a pos) 0 (cell i) = read a pos (pull e i) := by
  cases i <;> rfl

theorem closes_sound (holds : Holds eqs a b) {x y : Edge} {dest : Frame}
    (ok : closes eqs x y dest) (pos : Nat) :
    x.target = dest.left ∧ y.target = dest.right ∧
      Holds dest.eqs (transfer x a pos) (transfer y b pos) := by
  simp only [closes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  refine ⟨ok.1.1, ok.1.2, ?_⟩
  intro p mem
  rw [pull_sound, pull_sound]
  exact entails_sound holds (ok.2 p mem) pos

variable {g h : Machine} {c : Certificate}

private theorem simulate (checked : c.toList.all (validFrame g h c))
    (p : Bytes) (printable : p.all graphic) (pos j : Nat) (inside : j < c.size)
    (holds : Holds (frame c j).eqs a b) :
    runFrom g (frame c j).left a pos p = runFrom h (frame c j).right b pos p := by
  induction p generalizing pos j a b with
  | nil =>
    have ok := List.all_eq_true.mp checked (frame c j)
      (by simp [frame, Array.getElem?_eq_getElem inside, Array.getElem_mem])
    simp only [validFrame, Bool.and_eq_true, beq_iff_eq] at ok
    exact Prod.ext ok.1.1.2 (answers_sound holds ok.1.2 pos)
  | cons v vs ih =>
    have ok := List.all_eq_true.mp checked (frame c j)
      (by simp [frame, Array.getElem?_eq_getElem inside, Array.getElem_mem])
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp (show (graphic v && vs.all graphic) = true from printable)
    have inRange : v.toNat - 33 ∈ List.range width := by
      simp [graphic, UInt8.le_iff_toNat_le] at first
      simp [width]
      omega
    have step := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ inRange
    obtain ⟨valid, moves⟩ := Bool.and_eq_true_iff.mp step
    obtain ⟨left, right, next⟩ := closes_sound holds moves pos
    rw [runFrom, runFrom, left, right]
    exact ih rest (pos + 1) _ (of_decide_eq_true valid) next

/-- All input lengths, over the complete alphabet. The observation contains
    the original route ID and each encoded endpoint in its original order. -/
theorem sound {groups : Array Nat} (ok : accepts groups g h c)
    (p : Bytes) (printable : p.all graphic) : run g p = run h p := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  have initial : Holds (frame c 0).eqs (fun _ => 0) (fun _ => 0) := by
    rintro ⟨x,y⟩ _
    cases x <;> cases y <;> rfl
  have eq := simulate ok.2 p printable 0 0 ok.1.1.1.2 initial
  rw [ok.1.1.2, ok.1.2] at eq
  exact eq

theorem normalized {groups : Array Nat} (ok : accepts groups g h c)
    {raw p : Bytes} (path : canon raw = some p) : run g p = run h p :=
  sound ok p (canonical_of_success path).2.2

end GateStudy.TDFA
