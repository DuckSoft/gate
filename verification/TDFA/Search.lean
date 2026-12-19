import TDFA.Ordered

namespace GateStudy.TDFA.Ordered
open Spec Spec.Path Spec.Regex

variable (r : Program)

abbrev PC (r : Program) := Fin r.size

/-- Use exactly the branch-local search of the independent specification. -/
def reference (pos : Nat) (input : Bytes) : Search (PC r) Tags :=
  fun available pc t =>
    visit r pc pos input available t (input.length * r.size + available.length) (Nat.le_refl _)

private theorem alt (a b : Option Tags) : (a <|> b) = a.or b := by
  cases a <;> rfl

/-- Excess fuel cannot change the answer. -/
private theorem slack (i : PC r) (pos : Nat) (input : Bytes) (a : List (PC r))
    (t : Tags) (m n : Nat)
    (hm : input.length * r.size + a.length ≤ m)
    (hn : input.length * r.size + a.length ≤ n) :
    visit r i pos input a t m hm = visit r i pos input a t n hn := by
  induction m generalizing n i pos input a t with
  | zero =>
    have gone : i ∉ a := fun h => by have := List.length_pos_of_mem h; omega
    rw [visit.eq_def, visit.eq_def r i pos input a t n]
    simp [gone]
  | succ m ih =>
    by_cases e : i ∈ a
    · have nonempty := List.length_pos_of_mem e
      cases n with
      | zero => omega
      | succ n =>
        rw [visit.eq_def,visit.eq_def r i pos input a t (n+1)]
        simp only [e, ↓reduceDIte]
        cases op : r.code i with
        | byte lo hi next =>
          cases input with
          | nil => rfl
          | cons b tail =>
            by_cases cond : lo ≤ b ∧ b ≤ hi
            · simp only [cond]
              apply ih
            · simp [cond]
        | beginPath _ | endPath _ => simp only; split <;> first | rfl | apply ih
        | fork x y =>
          simp only [alt]
          congr 1 <;> apply ih
        | save _ _ => apply ih
        | _ => rfl
    · rw [visit.eq_def, visit.eq_def r i pos input a t n]
      simp [e]

private theorem insensitive (i : PC r) (pos : Nat) (input : Bytes) (a : List (PC r))
    (t u : Tags) (m : Nat) (hm : input.length * r.size + a.length ≤ m)
    (fail : visit r i pos input a t m hm = none) :
    visit r i pos input a u m hm = none := by
  induction m generalizing i pos input a t u with
  | zero =>
    have gone : i ∉ a := fun h => by have := List.length_pos_of_mem h; omega
    rw [visit.eq_def]
    simp [gone]
  | succ m ih =>
    rw [visit.eq_def] at fail ⊢
    by_cases e : i ∈ a
    · simp only [e, ↓reduceDIte] at fail ⊢
      cases op : r.code i <;> rw [op] at fail <;> simp only at fail ⊢
      case accept => contradiction
      case fork x y =>
        simp only [alt,Option.or_eq_none_iff] at fail ⊢
        exact ⟨ih _ _ _ _ _ _ _ fail.1, ih _ _ _ _ _ _ _ fail.2⟩
      case beginPath next =>
        split <;> simp_all only [↓reduceIte]
        exact ih _ _ _ _ _ _ _ fail
      case endPath next =>
        split <;> simp_all only [↓reduceIte]
        exact ih _ _ _ _ _ _ _ fail
      case save _ _ => exact ih _ _ _ _ _ _ _ fail
      case byte lo hi next =>
        cases input with
        | nil => rfl
        | cons b bs =>
          by_cases yes : lo ≤ b ∧ b ≤ hi
          · simp only [yes] at fail ⊢
            exact ih _ _ _ _ _ _ _ fail
          · simp [yes]
    · simp [e]

def after (pos : Nat) (input : Bytes) : Cont (PC r) Tags :=
  match input with
  | [] => fun _ _ => none
  | _ :: tail => reference r (pos+1) tail (List.finRange r.size)

theorem after_uniform (pos : Nat) (input : Bytes) : Uniform (after r pos input) := by
  intro i t u fail
  cases input with
  | nil => rfl
  | cons b tail => exact insensitive r i (pos+1) tail (List.finRange r.size) t u _ (Nat.le_refl _) fail

def instruction (pos : Nat) (input : Bytes) (q : PC r) : Op (PC r) Tags :=
  match r.code q with
  | .fail => .fail
  | .accept => .accept
  | .fork a b => .fork a b
  | .beginPath i => if pos = 0 then .jump i id else .fail
  | .endPath i => if input.isEmpty then .jump i id else .fail
  | .save slot i => .jump i (fun t j => if j = slot then some pos else t j)
  | .byte lo hi i =>
    match input with
    | b :: _ => if lo ≤ b ∧ b ≤ hi then .consume i else .fail
    | [] => .fail

theorem reference_equations (pos : Nat) (input : Bytes) :
    Equations (instruction r pos input) (after r pos input) (reference r pos input) := by
  intro a i t
  by_cases e : i ∈ a
  · have length : input.length * r.size + a.length =
        input.length * r.size + (a.erase i).length + 1 := by
      have := List.length_pos_of_mem e
      rw [List.length_erase_of_mem e]
      omega
    unfold reference
    rw [slack r i pos input a t _ (input.length * r.size + (a.erase i).length + 1) _ (Nat.le_of_eq length)]
    rw [visit.eq_def]
    simp only [e, ↓reduceIte, ↓reduceDIte, instruction]
    cases op : r.code i with
    | byte lo hi next =>
      cases input with
      | nil => rfl
      | cons b tail =>
        by_cases yes : lo ≤ b ∧ b ≤ hi
        · simp only [yes,after,reference]
          apply slack
        · simp [yes]
    | fork _ _ => simp only [alt]
    | beginPath _ => by_cases cond : pos = 0 <;> simp [cond]
    | endPath _ => cases input <;> rfl
    | _ => rfl
  · unfold reference
    rw [visit.eq_def]
    simp [e]

def empty : Tags := fun _ => none

/-- Try a new start only after all earlier threads, and only if there
    is no saved match. The EOF boundary also gets a start. -/
def offer (f : Frontier (PC r) Tags) : Frontier (PC r) Tags :=
  if f.saved.isSome then f else ⟨f.pending ++ [(r.entry,empty)],none⟩

private theorem offer_correct (f : Frontier (PC r) Tags) (k : Cont (PC r) Tags) :
    (offer r f).run k = (f.run k).or (k r.entry empty) := by
  cases f with
  | mk pending saved =>
    cases saved with
    | none => simp [offer,Frontier.run,List.findSome?_append]
    | some t =>
      simp only [offer, Option.isSome_some, ↓reduceIte, Frontier.run, Option.or_assoc]
      rfl

def step (pos : Nat) (input : Bytes) (f : Frontier (PC r) Tags) :=
  advance (instruction r pos input) (List.finRange r.size) (offer r f)

def scan (pos : Nat) (input : Bytes) (f : Frontier (PC r) Tags) : Option Tags :=
  match input with
  | [] => (step r pos [] f).saved
  | b :: tail => scan (pos+1) tail (step r pos (b::tail) f)

def starts (pos : Nat) (input : Bytes) :=
  (List.range (input.length + 1)).findSome? fun j =>
    reference r (pos+j) (input.drop j) (List.finRange r.size) r.entry empty

private theorem starts_cons (pos : Nat) (b : UInt8) (bs : Bytes) :
    starts r pos (b::bs) =
      (reference r pos (b::bs) (List.finRange r.size) r.entry empty).or
        (starts r (pos+1) bs) := by
  unfold starts
  rw [List.range_eq_range',List.range'_succ,List.range'_eq_map_range,List.findSome?_cons,List.findSome?_map]
  simp only [List.length_cons, Nat.add_zero,
    Nat.zero_add, List.drop_zero, Nat.add_assoc]
  simp only [Nat.add_comm 1]
  cases reference r pos (b :: bs) (List.finRange r.size) r.entry empty <;> rfl

private theorem eof (f : Frontier (PC r) Tags) (pos : Nat) :
    f.run (after r pos []) = f.saved := by
  have h : f.pending.findSome? (fun th => after r pos [] th.1 th.2) = none :=
    List.findSome?_eq_none_iff.mpr (by intros; rfl)
  simp [Frontier.run,h]

theorem scan_correct (pos : Nat) (input : Bytes) (f : Frontier (PC r) Tags) :
    scan r pos input f =
      (f.run (reference r pos input (List.finRange r.size))).or (starts r pos input) := by
  induction input generalizing pos f with
  | nil =>
    rw [scan, ← eof r _ pos, step, advance_correct (reference_equations r pos [])
      (after_uniform r pos []) (List.nodup_finRange _), offer_correct]
    simp [starts]
  | cons b bs ih =>
    rw [scan, ih]
    change ((step r pos (b::bs) f).run (after r pos (b::bs))).or _ = _
    rw [step,advance_correct (reference_equations r pos (b::bs))
      (after_uniform r pos (b::bs)) (List.nodup_finRange _), offer_correct, starts_cons,
      Option.or_assoc]

/-- All finite numbered programs and all byte paths, including empty
    matches, epsilon cycles and unmatched groups. Equality of the tag
    functions gives every slot, including a missing slot. -/
theorem search_correct (input : Bytes) :
    scan r 0 input ⟨[],none⟩ = Regex.search r input := by
  rw [scan_correct]
  simp [Frontier.run,starts, Regex.search, reference]
  rfl

end GateStudy.TDFA.Ordered
