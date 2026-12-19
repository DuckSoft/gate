import TDFA.Machine
import TDFA.Search

/- The compiler has only the start bit, lookahead and symbolic sources.
   Prove that substitution of the old register bank and current offset
   commutes with the entire ordered closure, including the fallback. -/
namespace GateStudy.TDFA.Ordered
open Spec Spec.Path Spec.Regex

variable {I B C : Type} [DecidableEq I] (h : B → C)

def Choice.map : Choice I B → Choice I C
  | .save t => .save (h t)
  | .next q t => .next q (h t)

def thread (t : Thread I B) : Thread I C := (t.1,h t.2)

def Frontier.map (f : Frontier I B) : Frontier I C :=
  ⟨f.pending.map (thread h), f.saved.map h⟩

inductive Sync : Op I B → Op I C → Prop where
  | fail : Sync .fail .fail
  | accept : Sync .accept .accept
  | consume (q : I) : Sync (.consume q) (.consume q)
  | fork (a b : I) : Sync (.fork a b) (.fork a b)
  | jump (q : I) (f : B → B) (g : C → C) (write : ∀ t, h (f t) = g (h t)) :
      Sync (.jump q f) (.jump q g)

variable {h} {src : I → Op I B} {dst : I → Op I C}
  (sync : ∀ q, Sync h (src q) (dst q))

include sync in
private theorem dfs_map (fuel : Nat) (free : List I) (pc : I) (t : B) :
    dfs dst fuel free pc (h t) =
      ((dfs src fuel free pc t).1, (dfs src fuel free pc t).2.map (Choice.map h)) := by
  induction fuel generalizing free pc t with
  | zero => rfl
  | succ n ih =>
    rw [dfs,dfs]
    split
    · generalize a : src pc = x
      generalize b : dst pc = y
      have ok := sync pc
      rw [a,b] at ok
      cases ok with
      | jump i f g write => simp only [← write,ih]
      | fork i j => simp only [ih,List.map_append]
      | _ => rfl
    · rfl

include sync in
private theorem forest_map (fuel : Nat) (free : List I) (todo : List (Thread I B)) :
    forest dst fuel free (todo.map (thread h)) =
      (forest src fuel free todo).map (Choice.map h) := by
  induction todo generalizing free with
  | nil => rfl
  | cons pair todo ih =>
    cases pair
    simp only [List.map_cons, thread, forest, dfs_map sync, List.map_append, ih]

private theorem pack_map (seen : List I) (saved : Option B) (xs : List (Choice I B)) :
    pack seen (saved.map h) (xs.map (Choice.map h)) = (pack seen saved xs).map h := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | save _ => rfl
    | next q t =>
      by_cases mem : q ∈ seen <;> simp [Choice.map,pack,mem,ih] <;> rfl

include sync in
theorem advance_map (all : List I) (f : Frontier I B) :
    advance dst all (f.map h) = (advance src all f).map h := by
  unfold advance
  simp only [Frontier.map,forest_map sync,pack_map]

variable (r : Program) {w : Nat} (slots : Fin w → Nat)

abbrev Cells (w : Nat) (T : Type) := Fin w → T
abbrev Sources (w : Nat) := Cells w Source

def select (t : Tags) : Cells w (Option Nat) := fun j => t (slots j)

def offset : Nat → Option Nat
  | 0 => none
  | n+1 => some n

def substitute (bank : Bank) (pos : Nat) (t : Sources w) : Cells w (Option Nat) :=
  fun j => offset (read bank pos (t j))

/-- Compile an instruction for just the requested endpoints. There is no
    current offset or path suffix in the symbolic control state. -/
def selected {V : Type} (boundary : V) (start : Bool) (look : Option UInt8)
    (q : PC r) : Op (PC r) (Cells w V) :=
  match r.code q with
  | .fail => .fail
  | .accept => .accept
  | .fork a b => .fork a b
  | .beginPath i => if start then .jump i id else .fail
  | .endPath i => if look.isNone then .jump i id else .fail
  | .save slot i => .jump i (fun t j => if slots j = slot then boundary else t j)
  | .byte lo hi i =>
    match look with
    | some b => if lo ≤ b ∧ b ≤ hi then .consume i else .fail
    | none => .fail

private theorem select_sync (pos : Nat) (p : Bytes) (q : PC r) :
    Sync (select slots) (instruction r pos p q)
      (selected r slots (some pos) (decide (pos = 0)) p.head? q) := by
  unfold instruction selected
  cases r.code q with
  | save slot i => exact .jump _ _ _ (fun _ => rfl)
  | beginPath i => by_cases e : pos = 0 <;> simp [e] <;> constructor <;> intros <;> rfl
  | endPath i => cases p <;> constructor <;> intros <;> rfl
  | byte lo hi i =>
    cases p with
    | nil => exact .fail
    | cons b _ => by_cases e : lo ≤ b ∧ b ≤ hi <;> simp [e] <;> constructor
  | _ => constructor

private theorem source_sync (pos : Nat) (bank : Bank) (start : Bool)
    (look : Option UInt8) (q : PC r) :
    Sync (substitute bank pos)
      (selected r slots Source.boundary start look q)
      (selected r slots (some pos) start look q) := by
  unfold selected
  cases r.code q with
  | save slot i =>
    apply Sync.jump
    intro t
    funext j
    by_cases eq : slots j = slot <;> simp [substitute,eq,read,offset]
  | beginPath i => cases start <;> constructor <;> intros <;> rfl
  | endPath i => cases look <;> constructor <;> intros <;> rfl
  | byte lo hi i =>
    cases look with
    | none => exact .fail
    | some b => by_cases e : lo ≤ b ∧ b ≤ hi <;> simp [e] <;> constructor
  | _ => constructor

def startWith {V : Type} (blank : V) (f : Frontier (PC r) V) :=
  if f.saved.isSome then f else ⟨f.pending ++ [(r.entry,blank)],none⟩

def symbolic (start : Bool) (look : Option UInt8) (f : Frontier (PC r) (Sources w)) :=
  advance (selected r slots Source.boundary start look) (List.finRange r.size)
    (startWith r (fun _ => Source.unset) f)

private theorem start_map (f : Frontier (PC r) B) (blank : B) (h : B → C) :
    (startWith r blank f).map h = startWith r (h blank) (f.map h) := by
  simp only [startWith,Frontier.map,Option.isSome_map]
  split
  · rfl
  · simp [thread]

/-- For any chosen list of endpoints, interpreting a generated transfer
    in the old bank gives the projection of the concrete next frontier.
    This covers all pending PCs in order and the optional saved match. -/
theorem symbolic_correct (bank : Bank) (pos : Nat) (p : Bytes)
    (f : Frontier (PC r) (Sources w)) (actual : Frontier (PC r) Tags)
    (rep : f.map (substitute bank pos) = actual.map (select slots)) :
    (symbolic r slots (decide (pos = 0)) p.head? f).map (substitute bank pos) =
      (step r pos p actual).map (select slots) := by
  unfold symbolic step offer
  rw [← advance_map (source_sync r slots pos bank _ _),
    ← advance_map (select_sync r slots pos p)]
  change advance _ _ _ = advance _ _ ((startWith r empty actual).map (select slots))
  rw [start_map,start_map,rep]
  rfl

end GateStudy.TDFA.Ordered
