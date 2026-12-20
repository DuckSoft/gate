import Tagged.MovesProof
import Loops

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.TDFA
open GateStudy.MovesProof (decode)

namespace GateStudy.ProjectionProof

abbrev Layout := Slice (Option moves.Source)
abbrev Program := Slice moves.Source

/-- The layout reconstructs every live cell of the original bank.
    Dead cells have no constraint. Shared cells each carry an equation. -/
def Related (layout : Layout) (a b : Bank) : Prop :=
  ∀ i : Usize, ∀ slot, layout.val[i.val]? = some (some slot) →
    match slot with
    | .Unset => a i.val = 0
    | .Old k => a i.val = b k.val
    | .Boundary => False

def update (op : Program) (bank : Bank) (pos : Nat) : Bank :=
  transfer ⟨0, op.val.map decode⟩ bank pos

variable {src dst : Layout} {old new : Program} {a b : Bank}

private theorem read_written (op : Program) (bank : Bank) (pos : Nat) (i : Usize)
    {v : moves.Source} (have_v : op.val[i.val]? = some v) :
    update op bank pos i.val = read bank pos (decode v) := by
  simp [update, transfer, move, have_v]

private theorem equals {s t : moves.Source}
    (h : moves.Source.Insts.CoreCmpPartialEqSource.eq s t = .ok true) : s = t := by
  cases s <;> cases t <;> simp [moves.Source.Insts.CoreCmpPartialEqSource.eq,
    moves.Source.read_discriminant, core.cmp.impls.PartialEqUsize.eq, lift] at h ⊢
  scalar_tac

theorem rename_correct (rel : Related src a b) (pos : Nat) {v renamed : moves.Source}
    (ok : moves.rename src v = .ok renamed) :
    read a pos (decode v) = read b pos (decode renamed) := by
  cases v with
  | Unset | Boundary => simp [moves.rename] at ok; subst renamed; rfl
  | Old i =>
    unfold moves.rename at ok
    obtain ⟨item, at_i, done⟩ := bind_inv ok
    cases item with
    | none => simp [core.option.Option.expect] at done
    | some s =>
      simp [core.option.Option.expect] at done
      subst renamed
      have same := rel i s (read_inv at_i)
      cases s with
      | Unset | Old => exact same
      | Boundary => contradiction

private theorem cell (rel : Related src a b) (pos : Nat) (slot v : moves.Source)
    (h : moves.check_cell src (some slot) v new = .ok true) :
    match slot with
    | .Unset => read a pos (decode v) = 0
    | .Old k => read a pos (decode v) = update new b pos k.val
    | .Boundary => False := by
  cases slot with
  | Unset =>
    unfold moves.check_cell at h
    obtain ⟨r,ok,eq⟩ := bind_inv h
    have := equals eq
    subst r
    exact rename_correct rel pos ok
  | Old k =>
    unfold moves.check_cell at h
    obtain ⟨x,have_x,h⟩ := bind_inv h
    obtain ⟨r,ok,eq⟩ := bind_inv h
    have := equals eq
    subst r
    exact (rename_correct rel pos ok).trans (read_written new b pos k (read_inv have_x)).symm
  | Boundary => simp [moves.check_cell] at h

private theorem cells (j : Usize) (lt : j.val < old.val.length)
    (i : Usize) (lo : i.val ≤ j.val)
    (pass : moves.projection_loop src dst old new i = .ok true) :
    ∃ slot value, dst.val[j.val]? = some slot ∧ old.val[j.val]? = some value ∧
      moves.check_cell src slot value new = .ok true := by
  have inside : i < old.len := by simp; omega
  rw [moves.projection_loop.eq_def] at pass
  dsimp only at pass
  rw [ite_eq_left inside] at pass
  obtain ⟨slot, hs, h⟩ := bind_inv pass
  obtain ⟨value, hv, h⟩ := bind_inv h
  obtain ⟨ok, check, h⟩ := bind_inv h
  cases ok with
  | false => simp at h
  | true =>
    by_cases same : i = j
    · subst i
      exact ⟨slot,value,read_inv hs,read_inv hv,check⟩
    · simp only [↓reduceIte] at h
      obtain ⟨k,next,go⟩ := bind_inv h
      have step := next_inv next
      have ne : i.val ≠ j.val := fun e => same (by scalar_tac)
      exact cells j lt k (by omega) go
termination_by j.val - i.val
decreasing_by omega

theorem projection_correct (pass : moves.projection src dst old new = .ok true)
    (rel : Related src a b) (pos : Nat) :
    Related dst (update old a pos) (update new b pos) := by
  unfold moves.projection at pass
  dsimp only at pass
  split at pass
  · simp at pass
  rename_i eq
  simp at eq
  intro i slot at_i
  have lt : i.val < dst.val.length := (List.getElem?_eq_some_iff.mp at_i).choose
  obtain ⟨s,v,entry,old_v,ok⟩ := cells i (by rwa [eq]) 0#usize (by simp) pass
  have ss := Option.some.inj (entry.symm.trans at_i)
  subst s
  have result := cell rel pos slot v ok
  cases slot <;> first | exact result | (rw [read_written old a pos i old_v]; exact result)

structure Step where
  dst : Layout
  old : Program
  new : Program

def Checked : Layout → List Step → Prop
  | _, [] => True
  | l, x :: xs => moves.projection l x.dst x.old x.new = .ok true ∧ Checked x.dst xs

def last : Layout → List Step → Layout
  | l, [] => l
  | _, x :: xs => last x.dst xs

def run (pick : Step → Program) (bank : Bank) (pos : Nat) : List Step → Bank
  | [] => bank
  | x :: xs => run pick (update (pick x) bank pos) (pos+1) xs

theorem through_path (rel : Related src a b) (pos : Nat) (xs : List Step)
    (ok : Checked src xs) :
    Related (last src xs) (run Step.old a pos xs) (run Step.new b pos xs) := by
  induction xs generalizing src a b pos with
  | nil => exact rel
  | cons x xs ih => exact ih (projection_correct ok.1 rel pos) (pos+1) ok.2

/-- The same renaming is used for every operand of the EOF result.
    Capture order, absent offsets and boundary positions all matter. -/
theorem finish_correct (rel : Related src a b) (pos : Nat) (xs : List Step)
    (ok : Checked src xs) (left right : List moves.Source)
    (finish : List.Forall₂ (fun x y => moves.rename (last src xs) x = .ok y) left right) :
    left.map (fun x => read (run Step.old a pos xs) (pos + xs.length) (decode x)) =
    right.map (fun x => read (run Step.new b pos xs) (pos + xs.length) (decode x)) := by
  have same := through_path rel pos xs ok
  induction finish with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons, rename_correct same (pos + xs.length) h, ih]

end GateStudy.ProjectionProof

#print axioms GateStudy.ProjectionProof.rename_correct
#print axioms GateStudy.ProjectionProof.projection_correct
#print axioms GateStudy.ProjectionProof.finish_correct
