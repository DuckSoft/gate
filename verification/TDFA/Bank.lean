import TDFA.Symbolic

namespace GateStudy.TDFA.Ordered
open Spec Spec.Path Spec.Regex

/-- Control contains no offsets. All endpoint history lives in a flat
    bank, one row per pending thread followed by the saved match. -/
structure Control (I : Type) where
  pending : List I
  saved : Bool

variable {I : Type} {w : Nat}

def shape {B} (f : Frontier I B) : Control I := ⟨f.pending.map Prod.fst, f.saved.isSome⟩

def old (base threadIndex width : Nat) : Sources width :=
  fun j => .old (base + threadIndex * width + j.val)

def threads (base width : Nat) : List I → List (Thread I (Sources width))
  | [] => []
  | q :: qs => (q,old base 0 width) :: threads (base + width) width qs

def load (base width : Nat) (c : Control I) : Frontier I (Sources width) :=
  ⟨threads base width c.pending,
    if c.saved then some (old base c.pending.length width) else none⟩

def flatten (f : Frontier I (Sources w)) : List Source :=
  f.pending.flatMap (fun th => List.ofFn th.2) ++
    match f.saved with
    | some t => List.ofFn t
    | none => []

def Stored (bank : Bank) (pos : Nat) (dest : Bank) (base : Nat) (xs : List Source) :=
  ∀ j s, xs[j]? = some s → dest (base+j) = read bank pos s

variable {bank dest : Bank} {pos base : Nat}

/-- A host may concatenate moves for several patterns in one transfer. -/
theorem transfer_stores (bank : Bank) (pos target : Nat) (pre xs post : List Source) :
    Stored bank pos (transfer ⟨target,pre ++ xs ++ post⟩ bank pos) pre.length xs := by
  intro j s at_j
  have lt := (List.getElem?_eq_some_iff.mp at_j).choose
  simp only [transfer, move, List.append_assoc]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left lt,at_j]
  rfl

private theorem head {t : Sources w} {xs : List Source}
    (ok : Stored bank pos dest base (List.ofFn t ++ xs)) (now : Nat) :
    substitute dest now (old base 0 w) = substitute bank pos t := by
  funext j
  have written := ok j.val (t j) (by
    rw [List.getElem?_append_left (by simp)]
    simp [j.isLt])
  simp [substitute,old,read,written]

private theorem tail {t : Sources w} {xs : List Source}
    (ok : Stored bank pos dest base (List.ofFn t ++ xs)) :
    Stored bank pos dest (base + w) xs := by
  intro j s at_j
  rw [Nat.add_assoc]
  apply ok
  rw [List.getElem?_append_right (by simp)]
  simpa using at_j

/-- Reading the next state is independent of the next boundary. A saved
    boundary was evaluated at the previous position before it was stored. -/
theorem reload (f : Frontier I (Sources w))
    (ok : Stored bank pos dest base (flatten f)) (now : Nat) :
    (load base w (shape f)).map (substitute dest now) = f.map (substitute bank pos) := by
  obtain ⟨pending,saved⟩ := f
  induction pending generalizing base with
  | nil =>
    cases saved with
    | none => rfl
    | some t =>
      have first := head (t := t) (xs := []) (base := base) (dest := dest)
        (pos := pos) (bank := bank) (by simpa [flatten] using ok) now
      exact congrArg (fun x => Frontier.mk [] (some x)) first
  | cons pair rest ih =>
    obtain ⟨q,t⟩ := pair
    let next : Frontier I (Sources w) := ⟨rest,saved⟩
    have step : Stored bank pos dest base (List.ofFn t ++ flatten next) := by
      simpa [flatten,next] using ok
    have first := head step now
    have later := ih (tail step)
    have older : old base (rest.length + 1) w = old (base + w) rest.length w := by
      funext j
      simp only [old,Nat.succ_mul]
      congr 1
      omega
    simp only [load,shape,Frontier.map,List.map_cons,List.length_map,List.length_cons,
      threads,older] at later ⊢
    simp only [Frontier.mk.injEq] at later
    simp [thread,first,later.1,later.2]

variable (r : Program) (slots : Fin w → Nat)

/-- A row of the implicit tagged machine. Only control, the start bit and
    one byte (or EOF) are inputs to code generation. -/
def compile (start : Bool) (state : Control (PC r)) (look : Option UInt8) :=
  symbolic r slots start look (load 0 w state)

/-- Execute parallel moves, then forget the old bank. EOF uses the same
    closure and reads only the saved thread. -/
def runFrom (pos : Nat) (state : Control (PC r)) (bank : Bank) :
    Bytes → Option (Cells w (Option Nat))
  | [] =>
    let eof := compile r slots (decide (pos = 0)) state none
    eof.saved.map (substitute bank pos)
  | b :: bs =>
    let row := compile r slots (decide (pos = 0)) state (some b)
    runFrom (pos+1) (shape row) (transfer ⟨0,flatten row⟩ bank pos) bs

theorem runFrom_correct (pos : Nat) (state : Control (PC r)) (bank : Bank)
    (p : Bytes) (actual : Frontier (PC r) Tags)
    (rep : (load 0 w state).map (substitute bank pos) = actual.map (select slots)) :
    runFrom r slots pos state bank p = (scan r pos p actual).map (select slots) := by
  induction p generalizing state actual pos bank with
  | nil =>
    rw [runFrom,scan]
    exact congrArg Frontier.saved (symbolic_correct r slots bank pos [] _ _ rep)
  | cons b bs ih =>
    rw [runFrom,scan]
    apply ih
    let edge := compile r slots (decide (pos = 0)) state (some b)
    have written : Stored bank pos (transfer ⟨0,flatten edge⟩ bank pos) 0 (flatten edge) := by
      simpa using transfer_stores bank pos 0 [] (flatten edge) []
    exact (reload edge written (pos+1)).trans
      (symbolic_correct r slots bank pos (b::bs) _ _ rep)

/-- For all programs, paths and requested endpoints, the generated symbolic
    rows reproduce reference captures. The initial bank may be arbitrary. -/
theorem compile_correct (p : Bytes) (initial : Bank) :
    runFrom r slots 0 ⟨[],false⟩ initial p = (Regex.search r p).map (select slots) := by
  rw [← search_correct,runFrom_correct r slots 0 _ initial p ⟨[],none⟩ rfl]

end GateStudy.TDFA.Ordered
