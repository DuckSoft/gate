import Spec.Path

/- A TDFA over Gate's printable path bytes. An offset uses the representation
   of the generated selector, including zero for an absent endpoint. -/
namespace GateStudy.TDFA
open GateStudy.Spec.Path

abbrev width := 94
abbrev Bank := Nat → Nat
abbrev Output := Option Nat × List Nat

inductive Source where
  | unset
  | old (slot : Nat)
  | boundary
  deriving DecidableEq, Repr

structure Edge where
  target : Nat
  moves : List Source
  deriving Inhabited

structure Row where
  count : Nat
  winner : Option Nat
  values : List Source
  edges : Array Edge
  deriving Inhabited

abbrev Machine := Array Row

-- For any accepted graph every indexed access is in range. A terminal
-- has no edges and stutters without touching its bank until the real EOF.
def row (g : Machine) (i : Nat) : Row := g[i]?.getD default

def edge (g : Machine) (i k : Nat) : Edge :=
  (row g i).edges[k]?.getD ⟨i, []⟩

def read (bank : Bank) (pos : Nat) : Source → Nat
  | .unset => 0
  | .old i => bank i
  | .boundary => pos + 1

-- RHS operands all read the pre-edge bank. An empty move on a stutter
-- preserves every cell. A shorter bank on a real edge drops its tail.
def move (e : Edge) (i : Nat) : Source := e.moves[i]?.getD (.old i)

def transfer (e : Edge) (bank : Bank) (pos : Nat) : Bank :=
  fun i => read bank pos (move e i)

def finish (r : Row) (bank : Bank) (pos : Nat) : Output :=
  (r.winner, r.values.map (read bank pos))

def runFrom (g : Machine) (q : Nat) (bank : Bank) (pos : Nat) : Bytes → Output
  | [] => finish (row g q) bank pos
  | b :: bs =>
    let e := edge g q (b.toNat - 33)
    runFrom g e.target (transfer e bank pos) (pos + 1) bs

def run (g : Machine) (p : Bytes) : Output := runFrom g 0 (fun _ => 0) 0 p

/-- A direct return may still use the length of the *entire* path. -/
theorem early_return (g : Machine) (q : Nat) (last : (row g q).edges = #[])
    (bank : Bank) (pos : Nat) (rest : Bytes) :
    runFrom g q bank pos rest = finish (row g q) bank (pos + rest.length) := by
  induction rest generalizing pos with
  | nil => rfl
  | cons b bs ih =>
    have stay : edge g q (b.toNat - 33) = ⟨q, []⟩ := by simp [edge, last]
    have same : transfer ⟨q, []⟩ bank pos = bank := by
      funext i
      simp [transfer, move, read]
    rw [runFrom, stay, same]
    simp only [ih, List.length_cons, Nat.add_right_comm pos 1, Nat.add_assoc pos bs.length 1]

def fits (count : Nat) : Source → Bool
  | .old i => i < count
  | _ => true

/-- The host supplies the number of requested groups per original route.
    Width zero is a terminal. Other rows must cover all 94 bytes. -/
def wellFormed (groups : Array Nat) (g : Machine) : Bool :=
  !g.isEmpty && g.all fun r =>
    let arity := match r.winner with
      | none => r.values.isEmpty
      | some id => groups[id]?.any (fun n => r.values.length == 2 * n)
    arity && r.values.all (fits r.count) &&
    (r.edges.isEmpty || r.edges.size == width) &&
    r.edges.all fun e => e.target < g.size &&
      e.moves.length == (row g e.target).count && e.moves.all (fits r.count)

end GateStudy.TDFA
