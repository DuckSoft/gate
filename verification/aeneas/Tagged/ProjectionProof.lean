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
    (ok : moves.rename src v = .ok (some renamed)) :
    read a pos (decode v) = read b pos (decode renamed) := by
  cases v with
  | Unset | Boundary =>
    simp [moves.rename] at ok
    subst renamed
    rfl
  | Old i =>
    unfold moves.rename at ok
    dsimp only at ok
    split at ok
    · have same := rel i renamed (read_inv ok)
      cases renamed with
      | Unset | Old => exact same
      | Boundary => contradiction
    · simp at ok

private theorem initial_slots (l : Layout) (j : Usize) (lt : j.val < l.val.length)
    (i : Usize) (lo : i.val ≤ j.val)
    (pass : moves.initial_layout_loop l i = .ok true) :
    ∃ slot, l.val[j.val]? = some slot ∧ moves.is_initial_slot slot = .ok true := by
  have inside : i < l.len := by simp; omega
  rw [moves.initial_layout_loop.eq_def] at pass
  dsimp only at pass
  rw [ite_eq_left inside] at pass
  obtain ⟨slot, hs, h⟩ := bind_inv pass
  obtain ⟨ok, check, h⟩ := bind_inv h
  cases ok with
  | false => simp at h
  | true =>
    by_cases same : i = j
    · subst i
      exact ⟨slot, read_inv hs, check⟩
    · simp only [↓reduceIte] at h
      obtain ⟨k, next, go⟩ := bind_inv h
      have step := next_inv next
      have ne : i.val ≠ j.val := fun e => same (by scalar_tac)
      exact initial_slots l j lt k (by omega) go
termination_by j.val - i.val
decreasing_by omega

theorem initial_layout_correct {l : Layout}
    (pass : moves.initial_layout l = .ok true) :
    Related l (fun _ => 0) (fun _ => 0) := by
  intro i slot at_i
  have lt : i.val < l.val.length := (List.getElem?_eq_some_iff.mp at_i).choose
  obtain ⟨s, entry, ok⟩ := initial_slots l i lt 0#usize (by simp) pass
  have ss := Option.some.inj (entry.symm.trans at_i)
  subst s
  cases slot with
  | Unset => rfl
  | Old k => rfl
  | Boundary => simp [moves.is_initial_slot] at ok

private theorem finish_slot_ok {l : Layout} {x y : moves.Source}
    (h : moves.check_finish_slot l x y = .ok true) :
    moves.rename l x = .ok (some y) := by
  unfold moves.check_finish_slot at h
  obtain ⟨o, ok, rest⟩ := bind_inv h
  cases o with
  | none => simp at rest
  | some r =>
    have eq := equals rest
    subst r
    exact ok

private theorem finish_slots (l : Layout) (old new : Program)
    (same_len : old.val.length = new.val.length)
    (i : Usize) (xs ys : List moves.Source)
    (hxs : old.val.drop i.val = xs) (hys : new.val.drop i.val = ys)
    (pass : moves.finish_projection_loop l old new i = .ok true) :
    List.Forall₂ (fun x y => moves.rename l x = .ok (some y)) xs ys := by
  induction xs generalizing i ys with
  | nil =>
    have len_old := congrArg List.length hxs
    have len_new := congrArg List.length hys
    simp only [List.length_drop, List.length_nil] at len_old len_new
    have hy0 : ys.length = 0 := by omega
    cases ys with
    | nil => exact .nil
    | cons => simp at hy0
  | cons x xs' ih =>
    obtain ⟨lt, at_old, k, inc, rest_old⟩ := slice_step hxs
    have lt_new : i.val < new.val.length := by
      have : i.val < old.val.length := by simpa using lt
      omega
    have hys_ne : ys ≠ [] := by
      intro empty
      have := congrArg List.length hys
      simp [empty] at this
      omega
    cases ys with
    | nil => contradiction
    | cons y ys' =>
      obtain ⟨_, at_new, k', inc', rest_new⟩ := slice_step hys
      have kk : k' = k := by
        have h1 := next_inv inc
        have h2 := next_inv inc'
        scalar_tac
      subst k'
      rw [moves.finish_projection_loop.eq_def] at pass
      dsimp only at pass
      rw [ite_eq_left lt, at_old, bind_ok, at_new, bind_ok] at pass
      obtain ⟨b, check, h⟩ := bind_inv pass
      cases b with
      | false => simp at h
      | true =>
        simp only [↓reduceIte, inc, bind_ok] at h
        exact .cons (finish_slot_ok check) (ih k ys' rest_old rest_new h)

theorem finish_projection_correct {l : Layout} {old new : Program}
    (pass : moves.finish_projection l old new = .ok true) :
    List.Forall₂ (fun x y => moves.rename l x = .ok (some y)) old.val new.val := by
  unfold moves.finish_projection at pass
  dsimp only at pass
  split at pass
  · simp at pass
  rename_i eq
  simp at eq
  exact finish_slots l old new eq 0#usize old.val new.val (by simp) (by simp) pass

private theorem cell (rel : Related src a b) (pos : Nat) (slot v : moves.Source)
    (h : moves.check_cell src (some slot) v new = .ok true) :
    match slot with
    | .Unset => read a pos (decode v) = 0
    | .Old k => read a pos (decode v) = update new b pos k.val
    | .Boundary => False := by
  cases slot with
  | Unset =>
    unfold moves.check_cell at h
    obtain ⟨o, ok, rest⟩ := bind_inv h
    cases o with
    | none => simp at rest
    | some r =>
      have := equals rest
      subst r
      exact rename_correct rel pos ok
  | Old k =>
    unfold moves.check_cell at h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨x, have_x, h⟩ := bind_inv h
      obtain ⟨o, ok, rest⟩ := bind_inv h
      cases o with
      | none => simp at rest
      | some r =>
        have := equals rest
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
      exact ⟨slot, value, read_inv hs, read_inv hv, check⟩
    · simp only [↓reduceIte] at h
      obtain ⟨k, next, go⟩ := bind_inv h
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
  obtain ⟨s, v, entry, old_v, ok⟩ := cells i (by rwa [eq]) 0#usize (by simp) pass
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
    (finish : List.Forall₂ (fun x y => moves.rename (last src xs) x = .ok (some y)) left right) :
    left.map (fun x => read (run Step.old a pos xs) (pos + xs.length) (decode x)) =
    right.map (fun x => read (run Step.new b pos xs) (pos + xs.length) (decode x)) := by
  have same := through_path rel pos xs ok
  induction finish with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons, rename_correct same (pos + xs.length) h, ih]

end GateStudy.ProjectionProof

#print axioms GateStudy.ProjectionProof.rename_correct
#print axioms GateStudy.ProjectionProof.initial_layout_correct
#print axioms GateStudy.ProjectionProof.finish_projection_correct
#print axioms GateStudy.ProjectionProof.projection_correct
#print axioms GateStudy.ProjectionProof.finish_correct
