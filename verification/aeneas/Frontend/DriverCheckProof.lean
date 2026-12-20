import Frontend.KeyProof
import Frontend.RoleProof
import Frontend.ClassesProof
import Frontend.PlainProof
import Live

/-!
# Host Driver Translation Validation Proofs (Frontend Layer)

Soundness proofs for the compile-time pure slice validators added to
`gate-codegen/src/{priority,closure,tagged/live}.rs` in Step 6c:

1. `priority::contains_sorted` & `priority::check_sorted_set`:
   replaces untrusted `slice::sort_unstable` and `slice::binary_search` in
   `automaton.rs::Nfa::{closure, determinize}`, discharging
   `RouteProof.Construction.perm` and `RouteProof.Boundary.reads`.
2. `priority::check_rank_order`:
   validates the priority-sorted route key slice, directly constructing
   `KeyProof.Sorted` (discharging `slice::sort_unstable_by_key`).
3. `closure::check_roles`:
   validates NFA ownership isolation, exclusion entry guards, and sticky
   terminal self-loops, directly constructing `RoleProof.Layout` and
   `SubsetProof.Edges` via `RoleProof.edges`.
4. `closure::check_classes`:
   validates ASCII byte-class representatives against every `Edge::Bytes` mask
   in the NFA, directly establishing `SubsetProof.class_move` without verifying
   `BTreeSet`/`BTreeMap` construction.
5. `live::check_live`:
   validates strictly-ascending, backward-closed capture liveness sets,
   directly constructing `PlainProof.NoTags` when the root live set is empty
   and exporting universal invariants for Layer-3 `Tagged/HostCheckProof.lean`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP GateStudy.Loops GateStudy.Spec GateStudy.Spec.Routing
open GateStudy.ClosureProof GateStudy.PruningProof GateStudy.SubsetProof
open GateStudy.TableProof GateStudy.BitProof GateStudy.ControlProof

namespace GateStudy.DriverCheckProof

/-! ## 0. Small Scalar & Slice Inversion Helpers -/

theorem sub_inv {x y z : Usize} (h : (x - y : Result Usize) = .ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  change UScalar.sub x y = Result.ok z at h
  unfold UScalar.sub at h
  split at h
  · simp at h
  · rename_i hge
    simp at h
    subst z
    refine ⟨by omega, ?_⟩
    have hx : x.val < 2 ^ System.Platform.numBits := by
      have := x.hBounds; simp [UScalarTy.numBits] at this ⊢; omega
    have hval : ((BitVec.ofNat System.Platform.numBits (x.val - y.val))#uscalar : Usize).val =
        (BitVec.ofNat System.Platform.numBits (x.val - y.val)).toNat := rfl
    rw [hval, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

theorem div_inv {x y z : Usize} (h : (x / y : Result Usize) = .ok z) :
    0 < y.val ∧ z.val = x.val / y.val := by
  change UScalar.div x y = Result.ok z at h
  unfold UScalar.div at h
  split at h
  · rename_i hne
    simp at h
    subst z
    have hy : y.val ≠ 0 := by
      intro h0
      have : y.bv = 0 := BitVec.eq_of_toNat_eq h0
      simp [this] at hne
    refine ⟨by omega, ?_⟩
    change (x.bv / y.bv).toNat = x.bv.toNat / y.bv.toNat
    exact BitVec.toNat_udiv
  · simp at h

theorem rem_inv {x y z : Usize} (h : (x % y : Result Usize) = .ok z) :
    0 < y.val ∧ z.val = x.val % y.val := by
  change UScalar.rem x y = Result.ok z at h
  unfold UScalar.rem at h
  split at h
  · rename_i hne
    simp at h
    subst z
    have hy : y.val ≠ 0 := by
      intro h0
      simp [h0] at hne
    refine ⟨by omega, ?_⟩
    change (x.bv % y.bv).toNat = x.bv.toNat % y.bv.toNat
    exact BitVec.toNat_umod
  · simp at h

theorem mul_inv {x y z : Usize} (h : (x * y : Result Usize) = .ok z) :
    z.val = x.val * y.val := by
  change UScalar.mul x y = Result.ok z at h
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst z; simp

theorem is_empty_inv {T : Type} {s : Slice T} {b : Bool}
    (h : core.slice.Slice.is_empty s = .ok b) :
    b = decide (s.val = []) := by
  unfold core.slice.Slice.is_empty at h
  simp at h
  exact h.symm

theorem sub_ok_of_le {x y : Usize} (hle : y.val ≤ x.val) :
    ∃ z : Usize, (x - y : Result Usize) = .ok z ∧ z.val = x.val - y.val := by
  change ∃ z, UScalar.sub x y = Result.ok z ∧ _
  have hnotlt : ¬ x.val < y.val := by omega
  let z : Usize := (BitVec.ofNat System.Platform.numBits (x.val - y.val))#uscalar
  have hok : UScalar.sub x y = Result.ok z := by
    unfold UScalar.sub
    simp [hnotlt, z]
  exact ⟨z, hok, (sub_inv hok).2⟩

theorem div_ok_of_pos {x y : Usize} (hpos : 0 < y.val) :
    ∃ z : Usize, (x / y : Result Usize) = .ok z ∧ z.val = x.val / y.val := by
  change ∃ z, UScalar.div x y = Result.ok z ∧ _
  have hne : y.bv ≠ 0#System.Platform.numBits := by
    intro h0
    have : y.val = 0 := congrArg BitVec.toNat h0
    omega
  let z : Usize := (x.bv / y.bv)#uscalar
  have hok : UScalar.div x y = Result.ok z := by
    unfold UScalar.div
    simp [hne, z]
  exact ⟨z, hok, (div_inv hok).2⟩

theorem add_ok_of_le {x y : Usize} (hle : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, (x + y : Result Usize) = .ok z ∧ z.val = x.val + y.val := by
  change ∃ z, UScalar.add x y = Result.ok z ∧ _
  have hlt : x.val + y.val < 2 ^ System.Platform.numBits := by
    have hpos : 0 < 2 ^ System.Platform.numBits := Nat.pos_of_ne_zero (by positivity)
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at hle
    omega
  let z : Usize := UScalar.ofNatCore (x.val + y.val) (by scalar_tac)
  have hok : UScalar.add x y = Result.ok z := by
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    simp [hlt, z]
  exact ⟨z, hok, add_inv hok⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hnotin, nd'⟩ := List.nodup_cons.mp nd
    have ha : a ∈ ys := hsub List.mem_cons_self
    have hsub' : xs ⊆ ys.erase a := fun y hy =>
      (List.mem_erase_of_ne (fun hya => by subst hya; exact hnotin hy)).mpr (hsub (List.mem_cons_of_mem _ hy))
    have hle := ih nd' hsub'
    have her : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-! ## 1. Binary Search & Sorted-Set Permutation (`priority.rs`) -/

def StrictlyAscending (s : Slice Usize) : Prop :=
  ∀ (a b : Nat) (x y : Usize), a < b → s.val[a]? = some x → s.val[b]? = some y → x.val < y.val

theorem strictly_ascending_nodup {s : Slice Usize} (h : StrictlyAscending s) :
    s.val.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := h i.val j.val s.val[i.val] s.val[j.val] hlt
      (List.getElem?_eq_getElem i.isLt) (List.getElem?_eq_getElem j.isLt)
    rw [hij] at this; omega
  · have := h j.val i.val s.val[j.val] s.val[i.val] hgt
      (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem i.isLt)
    rw [hij] at this; omega

private theorem is_strictly_ascending_loop_sound (s : Slice Usize) (i : Usize)
    (h : priority.is_strictly_ascending_loop s i = .ok true) :
    ∀ k x y, i.val ≤ k → 0 < k → s.val[k - 1]? = some x → s.val[k]? = some y → x.val < y.val := by
  have hdec : ∀ d (i : Usize), s.val.length - i.val = d →
      priority.is_strictly_ascending_loop s i = .ok true →
      ∀ k x y, i.val ≤ k → 0 < k → s.val[k - 1]? = some x → s.val[k]? = some y → x.val < y.val := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hd hrun k x y hle hpos hx hy
      have hk : k < s.val.length := (List.getElem?_eq_some_iff.mp hy).1
      rw [priority.is_strictly_ascending_loop.eq_def] at hrun
      dsimp only at hrun
      have hlen : i < s.len := by simp [Slice.len]; omega
      simp only [ite_eq_left hlen] at hrun
      obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
      obtain ⟨v1, hv1, hrun⟩ := bind_inv hrun
      obtain ⟨v2, hv2, hrun⟩ := bind_inv hrun
      have hi2v := (sub_inv hi2).2
      split at hrun
      · simp at hrun
      rename_i hltv
      obtain ⟨i5, hi5, hrun⟩ := bind_inv hrun
      have hi5v : i5.val = i.val + 1 := next_inv hi5
      by_cases heq : k = i.val
      · subst heq
        have h1 : x = v1 := Option.some.inj (hx.symm.trans (hi2v ▸ read_inv hv1))
        have h2 : y = v2 := Option.some.inj (hy.symm.trans (read_inv hv2))
        subst h1 h2
        scalar_tac
      · exact ih (s.val.length - i5.val) (by omega) i5 rfl hrun k x y (by omega) hpos hx hy
  exact hdec (s.val.length - i.val) i rfl h

theorem is_strictly_ascending_sound {s : Slice Usize}
    (h : priority.is_strictly_ascending s = .ok true) : StrictlyAscending s := by
  have adj := is_strictly_ascending_loop_sound s 1#usize h
  intro a b x y hab hx hy
  have hb : b < s.val.length := (List.getElem?_eq_some_iff.mp hy).1
  induction b generalizing y with
  | zero => omega
  | succ b ih =>
    have hprev_get : s.val[b]? = some s.val[b] := List.getElem?_eq_getElem (by omega)
    have hstep : s.val[b].val < y.val := adj (b + 1) s.val[b] y (by simp) (by omega) hprev_get hy
    by_cases hprev : a = b
    · subst hprev
      have hx' : x = s.val[a] := Option.some.inj (hx.symm.trans hprev_get)
      subst hx'; exact hstep
    · exact Nat.lt_trans (ih s.val[b] (by omega) hprev_get (by omega)) hstep

private theorem contains_sorted_loop_true (s : Slice Usize) (target : Usize) :
    ∀ d (lo hi : Usize), hi.val - lo.val = d →
      priority.contains_sorted_loop s target lo hi = .ok true →
      target ∈ s.val := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hrun
    rw [priority.contains_sorted_loop.eq_def] at hrun
    split at hrun
    · rename_i hlt
      obtain ⟨diff, hdiff, hrun⟩ := bind_inv hrun
      obtain ⟨half, hhalf, hrun⟩ := bind_inv hrun
      obtain ⟨mid, hmid, hrun⟩ := bind_inv hrun
      obtain ⟨val, hval, hrun⟩ := bind_inv hrun
      have hdiffv : diff.val = hi.val - lo.val := (sub_inv hdiff).2
      have hhalfv : half.val = diff.val / 2 := (div_inv hhalf).2
      have hmidv : mid.val = lo.val + half.val := add_inv hmid
      split at hrun
      · rename_i heq
        subst heq
        exact List.mem_of_getElem? (read_inv hval)
      · split at hrun
        · obtain ⟨lo1, hlo1, hrun⟩ := bind_inv hrun
          have hlo1v : lo1.val = mid.val + 1 := next_inv hlo1
          exact ih (hi.val - lo1.val) (by scalar_tac) lo1 hi rfl hrun
        · exact ih (mid.val - lo.val) (by scalar_tac) lo mid rfl hrun
    · simp at hrun

theorem contains_sorted_true {s : Slice Usize} {target : Usize}
    (h : priority.contains_sorted s target = .ok true) : target ∈ s.val :=
  contains_sorted_loop_true s target _ 0#usize s.len rfl h

private theorem contains_sorted_loop_complete (s : Slice Usize) (asc : StrictlyAscending s)
    (target : Usize) :
    ∀ d (lo hi : Usize), hi.val - lo.val = d →
      hi.val ≤ s.val.length →
      (∃ idx, lo.val ≤ idx ∧ idx < hi.val ∧ s.val[idx]? = some target) →
      priority.contains_sorted_loop s target lo hi = .ok true := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hhi ⟨idx, hlo, hlt, hget⟩
    have hlo_lt_hi : lo < hi := by scalar_tac
    rw [priority.contains_sorted_loop.eq_def]
    simp only [ite_eq_left hlo_lt_hi]
    obtain ⟨diff, hdiff_eq, hdiffv⟩ := sub_ok_of_le (x := hi) (y := lo) (by omega)
    obtain ⟨half, hhalf_eq, hhalfv⟩ := div_ok_of_pos (x := diff) (y := 2#usize) (by decide)
    have hhalf_val : half.val = (hi.val - lo.val) / 2 := by rw [hhalfv, hdiffv]; rfl
    have hmid_lt_hi : lo.val + half.val < hi.val := by omega
    obtain ⟨mid, hmid_eq, hmidv⟩ := add_ok_of_le (x := lo) (y := half)
      (by have := hi.hBounds; scalar_tac)
    have hmid_lt_len : mid.val < s.val.length := by omega
    have hmid_get : s.val[mid.val]? = some s.val[mid.val] := List.getElem?_eq_getElem hmid_lt_len
    have hidx_eq : Slice.index_usize s mid = .ok s.val[mid.val] := read_at hmid_get
    simp only [hdiff_eq, hhalf_eq, hmid_eq, hidx_eq, bind_ok]
    by_cases heq : s.val[mid.val] = target
    · simp [heq]
    · simp only [ite_eq_right heq]
      by_cases hval_lt : s.val[mid.val] < target
      · simp only [ite_eq_left hval_lt]
        have hmid_lt_idx : mid.val < idx := by
          by_contra hge
          have hle : idx ≤ mid.val := by omega
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
          · exact heq (Option.some.inj (hmid_get.symm.trans hget))
          · have hlt_v := asc idx mid.val target s.val[mid.val] hlt' hget hmid_get
            have : s.val[mid.val].val < target.val := by scalar_tac
            omega
        obtain ⟨lo1, hlo1_eq, hlo1v⟩ := add_ok_of_le (x := mid) (y := 1#usize)
          (by have := hi.hBounds; scalar_tac)
        have hlo1_val : lo1.val = mid.val + 1 := by simpa using hlo1v
        simp only [hlo1_eq, bind_ok]
        exact ih (hi.val - lo1.val) (by omega) lo1 hi rfl hhi ⟨idx, by omega, hlt, hget⟩
      · simp only [ite_eq_right hval_lt]
        have hidx_lt_mid : idx < mid.val := by
          by_contra hge
          have hle : mid.val ≤ idx := by omega
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
          · exact heq (Option.some.inj (hmid_get.symm.trans hget))
          · have hlt_v := asc mid.val idx s.val[mid.val] target hlt' hmid_get hget
            have : target.val ≤ s.val[mid.val].val := by scalar_tac
            omega
        exact ih (mid.val - lo.val) (by omega) lo mid rfl (by omega)
          ⟨idx, hlo, hidx_lt_mid, hget⟩

theorem contains_sorted_iff {s : Slice Usize} (asc : StrictlyAscending s) (target : Usize) :
    priority.contains_sorted s target = .ok true ↔ target ∈ s.val := by
  constructor
  · exact contains_sorted_true
  · intro hmem
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact contains_sorted_loop_complete s asc s.val[idx] s.val.length 0#usize s.len
      (by simp [Slice.len]) (by simp [Slice.len])
      ⟨idx, by simp, by simp [Slice.len]; exact hidx, List.getElem?_eq_getElem hidx⟩

private theorem all_in_sorted_loop_sound (raw sorted : Slice Usize) (j : Usize)
    (h : priority.all_in_sorted_loop raw sorted j = .ok true) :
    ∀ k x, j.val ≤ k → raw.val[k]? = some x → x ∈ sorted.val := by
  have hdec : ∀ d (j : Usize), raw.val.length - j.val = d →
      priority.all_in_sorted_loop raw sorted j = .ok true →
      ∀ k x, j.val ≤ k → raw.val[k]? = some x → x ∈ sorted.val := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j hd hrun k x hjk hx
      have hk : k < raw.val.length := (List.getElem?_eq_some_iff.mp hx).1
      rw [priority.all_in_sorted_loop.eq_def] at hrun
      dsimp only at hrun
      have hlt : j < raw.len := by simp [Slice.len]; omega
      simp only [ite_eq_left hlt] at hrun
      obtain ⟨v, hv, hrun⟩ := bind_inv hrun
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      cases b with
      | false => simp at hrun
      | true =>
        simp only [ite_true] at hrun
        obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
        have hj1v : j1.val = j.val + 1 := next_inv hj1
        by_cases heq : k = j.val
        · subst heq
          have hv' : x = v := Option.some.inj (hx.symm.trans (read_inv hv))
          subst hv'
          exact contains_sorted_true hb
        · exact ih (raw.val.length - j1.val) (by omega) j1 rfl hrun k x (by omega) hx
  exact hdec (raw.val.length - j.val) j rfl h

/-- Discharges `slice::sort_unstable` (`RouteProof.Construction.perm`) and
    `slice::binary_search` (`RouteProof.Boundary.reads`) from a single
    `priority::check_sorted_set` validation on duplicate-free closure output. -/
theorem check_sorted_set_perm {raw sorted : Slice Usize}
    (nd : raw.val.Nodup)
    (h : priority.check_sorted_set raw sorted = .ok true) :
    sorted.val.Perm raw.val ∧
      ∀ v, priority.contains_sorted sorted v = .ok true ↔ v ∈ raw.val := by
  unfold priority.check_sorted_set at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hlen
  have hlen_eq : raw.val.length = sorted.val.length := by simpa using hlen
  obtain ⟨b, hb, h⟩ := bind_inv h
  cases b with
  | false => simp at h
  | true =>
    simp only [ite_true] at h
    have asc := is_strictly_ascending_sound hb
    have hsub : ∀ x ∈ raw.val, x ∈ sorted.val := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      exact all_in_sorted_loop_sound raw sorted 0#usize h k raw.val[k] (by simp)
        (List.getElem?_eq_getElem hk)
    have hsub_rev : ∀ x ∈ sorted.val, x ∈ raw.val := by
      intro x hx
      by_contra hnot
      have hsub' : raw.val ⊆ sorted.val.erase x := by
        intro y hy
        exact (List.mem_erase_of_ne (fun hxy => by subst hxy; exact hnot hy)).mpr (hsub y hy)
      have hcard := nodup_length_le_of_subset nd hsub'
      have herase : (sorted.val.erase x).length = sorted.val.length - 1 :=
        List.length_erase_of_mem hx
      have hpos : 0 < sorted.val.length := List.length_pos_of_mem hx
      omega
    have hperm : sorted.val.Perm raw.val :=
      (List.perm_ext_iff_of_nodup (strictly_ascending_nodup asc) nd).mpr
        (fun x => ⟨hsub_rev x, hsub x⟩)
    refine ⟨hperm, fun v => ?_⟩
    rw [contains_sorted_iff asc v]
    exact hperm.mem_iff

/-! ## 2. Priority Rank Ordering (`priority::check_rank_order`) -/

private theorem key_before_le {a b : KeyProof.Key}
    (h : priority.key_before a b = .ok true) : KeyProof.le a b := by
  rcases a with ⟨k1, d1, id1⟩
  rcases b with ⟨k2, d2, id2⟩
  unfold priority.key_before at h
  change (if (k1 != k2) = true then Result.ok (decide (k1 < k2))
    else if (d1 != d2) = true then Result.ok (decide (d1 > d2))
    else Result.ok (decide (id1 < id2))) = Result.ok true at h
  unfold KeyProof.le
  split at h
  · rename_i hk
    simp only [Result.ok.injEq, decide_eq_true_eq] at h
    exact .inl (by scalar_tac)
  · rename_i hk
    have hkeq : k1.val = k2.val := by simpa using hk
    split at h
    · rename_i hd
      simp only [Result.ok.injEq, decide_eq_true_eq] at h
      exact .inr ⟨hkeq, .inl (by scalar_tac)⟩
    · rename_i hd
      have hdeq : d1.val = d2.val := by simpa using hd
      simp only [Result.ok.injEq, decide_eq_true_eq] at h
      exact .inr ⟨hkeq, .inr ⟨hdeq, by scalar_tac⟩⟩

private theorem clear_seen_loop_sound (seen out : Slice Bool) (i : Usize)
    (h : priority.clear_seen_loop seen i = .ok out) :
    out.val.length = seen.val.length ∧
      (∀ k, k < i.val → out.val[k]? = seen.val[k]?) ∧
      (∀ k, i.val ≤ k → k < out.val.length → out.val[k]? = some false) := by
  have hdec : ∀ d (seen : Slice Bool) (i : Usize), seen.val.length - i.val = d →
      priority.clear_seen_loop seen i = .ok out →
      out.val.length = seen.val.length ∧
        (∀ k, k < i.val → out.val[k]? = seen.val[k]?) ∧
        (∀ k, i.val ≤ k → k < out.val.length → out.val[k]? = some false) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro seen i hd hrun
      rw [priority.clear_seen_loop.eq_def] at hrun
      dsimp only at hrun
      split at hrun
      · rename_i hlt
        have hilt : i.val < seen.val.length := by scalar_tac
        obtain ⟨s, hs, hrun⟩ := bind_inv hrun
        obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
        have hi2v : i2.val = i.val + 1 := next_inv hi2
        have hs_val : s.val = seen.val.set i.val false := by
          have hspec := Slice.update_spec seen i false hilt
          rw [hs, spec_ok] at hspec
          rw [hspec]; simp [Slice.set, Slice.setAtNat]
        have hlen_s : s.val.length = seen.val.length := by rw [hs_val, List.length_set]
        have hrec := ih (s.val.length - i2.val) (by omega) s i2 rfl hrun
        refine ⟨hrec.1.trans hlen_s, ?_, ?_⟩
        · intro k hk
          rw [hrec.2.1 k (by omega), hs_val, List.getElem?_set_ne (by omega)]
        · intro k hge hk
          by_cases heq : k = i.val
          · subst heq
            rw [hrec.2.1 i.val (by omega), hs_val, List.getElem?_set_self hilt]
          · exact hrec.2.2 k (by omega) hk
      · simp at hrun
        subst hrun
        refine ⟨rfl, fun _ _ => rfl, fun k hge hk => ?_⟩
        scalar_tac
  exact hdec (seen.val.length - i.val) seen i rfl h

private theorem index_mut_set {T : Type} {s : Slice T} {i : Usize} {v : T} {back : T → Slice T}
    (hi : i.val < s.val.length)
    (h : Slice.index_mut_usize s i = .ok (v, back)) (w : T) :
    (back w).val = s.val.set i.val w := by
  have hspec := Slice.index_mut_usize_spec s i hi
  rw [h, spec_ok] at hspec
  rw [hspec.2]; simp [Slice.set, Slice.setAtNat]

private theorem check_rank_order_loop_sound
    (ranked : Slice KeyProof.Key) (seen outSeen : Slice Bool) (i : Usize)
    (hlen : seen.val.length = ranked.val.length)
    (hseen : ∀ k, k < seen.val.length →
      (seen.val[k]? = some true ↔ ∃ j, j < i.val ∧ (ranked.val[j]?.map (fun t => t.2.2.val)) = some k))
    (h : priority.check_rank_order_loop ranked seen i = .ok (true, outSeen)) :
    (∀ j x, i.val ≤ j → ranked.val[j]? = some x → x.2.2.val < ranked.val.length) ∧
    (∀ j1 j2 x1 x2, i.val ≤ j2 → j1 < j2 →
      ranked.val[j1]? = some x1 → ranked.val[j2]? = some x2 → x1.2.2.val ≠ x2.2.2.val) ∧
    (∀ j x1 x2, i.val ≤ j → 0 < j →
      ranked.val[j - 1]? = some x1 → ranked.val[j]? = some x2 → KeyProof.le x1 x2) := by
  have hdec : ∀ d (seen : Slice Bool) (i : Usize), ranked.val.length - i.val = d →
      seen.val.length = ranked.val.length →
      (∀ k, k < seen.val.length →
        (seen.val[k]? = some true ↔ ∃ j, j < i.val ∧ (ranked.val[j]?.map (fun t => t.2.2.val)) = some k)) →
      priority.check_rank_order_loop ranked seen i = .ok (true, outSeen) →
      (∀ j x, i.val ≤ j → ranked.val[j]? = some x → x.2.2.val < ranked.val.length) ∧
      (∀ j1 j2 x1 x2, i.val ≤ j2 → j1 < j2 →
        ranked.val[j1]? = some x1 → ranked.val[j2]? = some x2 → x1.2.2.val ≠ x2.2.2.val) ∧
      (∀ j x1 x2, i.val ≤ j → 0 < j →
        ranked.val[j - 1]? = some x1 → ranked.val[j]? = some x2 → KeyProof.le x1 x2) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro seen i hd hlen' hseen' hrun
      rw [priority.check_rank_order_loop.eq_def] at hrun
      dsimp only at hrun
      split at hrun
      · rename_i hlt
        obtain ⟨⟨k1, d1, id1⟩, hget, hrun⟩ := bind_inv hrun
        have hri : ranked.val[i.val]? = some (k1, d1, id1) := read_inv hget
        change (if id1 ≥ ranked.len then _ else _) = _ at hrun
        by_cases hid_ge : id1 ≥ ranked.len
        · simp only [hid_ge, ↓reduceIte] at hrun; simp at hrun
        · simp only [hid_ge, ↓reduceIte] at hrun
          have hid_bound : id1.val < ranked.val.length := by scalar_tac
          obtain ⟨b, hb, hrun⟩ := bind_inv hrun
          cases b with
          | true => simp at hrun
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨⟨_, back⟩, hmut, hrun⟩ := bind_inv hrun
            have hmut_spec : (back true).val = seen.val.set id1.val true :=
              index_mut_set (by omega) hmut true
            have hback_len : (back true).val.length = ranked.val.length := by
              rw [hmut_spec, List.length_set, hlen']
            have hnot_prev : ∀ j, j < i.val →
                (ranked.val[j]?.map (fun t => t.2.2.val)) ≠ some id1.val := by
              intro j hj heq
              have htrue := (hseen' id1.val (by omega)).mpr ⟨j, hj, heq⟩
              have hfalse := read_inv hb
              rw [htrue] at hfalse
              cases hfalse
            have hnext_seen : ∀ k, k < (back true).val.length →
                ((back true).val[k]? = some true ↔
                  ∃ j, j < i.val + 1 ∧ (ranked.val[j]?.map (fun t => t.2.2.val)) = some k) := by
              intro k hk
              rw [hmut_spec]
              by_cases hkid : k = id1.val
              · subst hkid
                rw [List.getElem?_set_self (by omega)]
                refine ⟨fun _ => ⟨i.val, by omega, by simp [hri]⟩, fun _ => rfl⟩
              · rw [List.getElem?_set_ne (Ne.symm hkid), hseen' k (by omega)]
                constructor
                · rintro ⟨j, hj, eq⟩; exact ⟨j, by omega, eq⟩
                · rintro ⟨j, hj, eq⟩
                  by_cases hji : j = i.val
                  · subst hji; simp [hri] at eq; exact absurd eq.symm hkid
                  · exact ⟨j, by omega, eq⟩
            have step_res : (0 < i.val → ∀ x1, ranked.val[i.val - 1]? = some x1 →
                KeyProof.le x1 (k1, d1, id1)) ∧
                ∃ i_next : Usize, i_next.val = i.val + 1 ∧
                  priority.check_rank_order_loop ranked (back true) i_next = .ok (true, outSeen) := by
              split at hrun
              · rename_i hpos
                obtain ⟨i5, hi5, hrun⟩ := bind_inv hrun
                obtain ⟨prev, hprev, hrun⟩ := bind_inv hrun
                obtain ⟨b1, hb1, hrun⟩ := bind_inv hrun
                cases b1 with
                | false => simp at hrun
                | true =>
                  simp only [ite_true] at hrun
                  obtain ⟨i6, hi6, hrun⟩ := bind_inv hrun
                  have hi5v := (sub_inv hi5).2
                  refine ⟨fun _ x1 hx1 => ?_, i6, next_inv hi6, hrun⟩
                  have hprev_eq : x1 = prev := Option.some.inj (hx1.symm.trans (hi5v ▸ read_inv hprev))
                  subst hprev_eq
                  exact key_before_le hb1
              · rename_i hzero
                obtain ⟨i5, hi5, hrun⟩ := bind_inv hrun
                refine ⟨fun hpos => by scalar_tac, i5, next_inv hi5, hrun⟩
            obtain ⟨hle_i, i_next, hinext, hrun_next⟩ := step_res
            have hrec := ih (ranked.val.length - i_next.val) (by scalar_tac) (back true) i_next rfl
              hback_len (by simpa [hinext] using hnext_seen) hrun_next
            refine ⟨?_, ?_, ?_⟩
            · intro j x hge hx
              by_cases hji : j = i.val
              · subst hji
                have : x = (k1, d1, id1) := Option.some.inj (hx.symm.trans hri)
                subst this; exact hid_bound
              · exact hrec.1 j x (by omega) hx
            · intro j1 j2 x1 x2 hge hlt12 hx1 hx2
              by_cases hj2i : j2 = i.val
              · subst hj2i
                have hx2' : x2 = (k1, d1, id1) := Option.some.inj (hx2.symm.trans hri)
                subst hx2'
                intro heq
                apply hnot_prev j1 hlt12
                simp [hx1, heq]
              · exact hrec.2.1 j1 j2 x1 x2 (by omega) hlt12 hx1 hx2
            · intro j x1 x2 hge hpos hx1 hx2
              by_cases hji : j = i.val
              · subst hji
                have hx2' : x2 = (k1, d1, id1) := Option.some.inj (hx2.symm.trans hri)
                subst hx2'
                exact hle_i hpos x1 hx1
              · exact hrec.2.2 j x1 x2 (by omega) hpos hx1 hx2
      · simp at hrun
        refine ⟨fun j x hge hx => by
                  have := (List.getElem?_eq_some_iff.mp hx).1; scalar_tac,
                fun j1 j2 x1 x2 hge _ _ hx2 => by
                  have := (List.getElem?_eq_some_iff.mp hx2).1; scalar_tac,
                fun j x1 x2 hge _ _ hx2 => by
                  have := (List.getElem?_eq_some_iff.mp hx2).1; scalar_tac⟩
  exact hdec (ranked.val.length - i.val) seen i rfl hlen hseen h

private theorem pairwise_of_adj {α : Type} {R : α → α → Prop}
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    {xs : List α} (hadj : ∀ j x1 x2, 0 < j → xs[j - 1]? = some x1 → xs[j]? = some x2 → R x1 x2) :
    xs.Pairwise R := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : R xs[b] xs[b + 1] :=
      hadj (b + 1) xs[b] xs[b + 1] (by omega) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem hb)
    by_cases heq : a = b
    · subst heq; exact hstep
    · exact trans (ih (by omega) (by omega)) hstep

private theorem key_le_trans {a b c : KeyProof.Key}
    (hab : KeyProof.le a b) (hbc : KeyProof.le b c) : KeyProof.le a c := by
  rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> rcases hbc with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, .inl (by omega)⟩
  · exact .inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩

private theorem check_rank_order_facts (ranked : Slice KeyProof.Key) (seen outSeen : Slice Bool)
    (check : priority.check_rank_order ranked seen = .ok (true, outSeen)) :
    (∀ (j : Nat) (x : KeyProof.Key), ranked.val[j]? = some x → x.2.2.val < ranked.val.length) ∧
    (∀ (j1 j2 : Nat) (x1 x2 : KeyProof.Key), j1 < j2 →
      ranked.val[j1]? = some x1 → ranked.val[j2]? = some x2 → x1.2.2.val ≠ x2.2.2.val) ∧
    (∀ (j : Nat) (x1 x2 : KeyProof.Key), 0 < j →
      ranked.val[j - 1]? = some x1 → ranked.val[j]? = some x2 → KeyProof.le x1 x2) := by
  unfold priority.check_rank_order at check
  dsimp only at check
  split at check
  · simp at check
  rename_i hseen_len
  have hseen_eq : seen.val.length = ranked.val.length := by simpa using hseen_len
  obtain ⟨seen1, hclear, hloop⟩ := bind_inv check
  have hcl := clear_seen_loop_sound seen seen1 0#usize hclear
  have hfacts := check_rank_order_loop_sound ranked seen1 outSeen 0#usize
    (hcl.1.trans hseen_eq)
    (fun k hk => by
      have hfalse := hcl.2.2 k (by simp) hk
      simp [hfalse])
    hloop
  exact ⟨fun j x hx => hfacts.1 j x (by simp) hx,
         fun j1 j2 x1 x2 hlt hx1 hx2 => hfacts.2.1 j1 j2 x1 x2 (by simp) hlt hx1 hx2,
         fun j x1 x2 hpos hx1 hx2 => hfacts.2.2 j x1 x2 (by simp) hpos hx1 hx2⟩

/-- Discharges `slice::sort_unstable_by_key` by constructing `KeyProof.Sorted`
    directly from a passing `priority::check_rank_order` call. -/
def check_rank_order_sorted {n : Nat} (rules : Rules n)
    (ranked : Slice KeyProof.Key) (seen outSeen : Slice Bool)
    (hlen : ranked.val.length = n)
    (key : Fin n → KeyProof.Key)
    (calls : ∀ i : Fin n, ∃ k path id, KeyProof.Represents (rules i).matcher k path ∧
      id.val = i.val ∧ priority.key k path id = .ok (key i))
    (aligned : ∀ (j : Nat) (x : KeyProof.Key) (hbound : x.2.2.val < n),
      ranked.val[j]? = some x → x = key ⟨x.2.2.val, hbound⟩)
    (check : priority.check_rank_order ranked seen = .ok (true, outSeen)) :
    KeyProof.Sorted rules := by
  have hfacts := check_rank_order_facts ranked seen outSeen check
  let indices : List (Fin n) :=
    (List.finRange ranked.val.length).map fun j =>
      ⟨ranked.val[j.val].2.2.val, by
        rw [← hlen]
        exact hfacts.1 j.val ranked.val[j.val] (List.getElem?_eq_getElem j.isLt)⟩
  have hnodup : indices.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    have hlen_i : indices.length = ranked.val.length := by simp [indices]
    have ha : a.val < ranked.val.length := by omega
    have hb : b.val < ranked.val.length := by omega
    have heq : ranked.val[a.val].2.2.val = ranked.val[b.val].2.2.val := by
      have := congrArg Fin.val hab
      simpa [indices] using this
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hfacts.2.1 a.val b.val ranked.val[a.val] ranked.val[b.val] hlt
        (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb) heq
    · exact hfacts.2.1 b.val a.val ranked.val[b.val] ranked.val[a.val] hgt
        (List.getElem?_eq_getElem hb) (List.getElem?_eq_getElem ha) heq.symm
  have hperm : indices.Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)).mpr ?_
    intro x
    refine ⟨fun _ => List.mem_finRange x, fun _ => ?_⟩
    by_contra hnot
    have hsub : indices ⊆ (List.finRange n).erase x := by
      intro y hy
      exact (List.mem_erase_of_ne (fun hxy => by subst hxy; exact hnot hy)).mpr (List.mem_finRange y)
    have hcard := nodup_length_le_of_subset hnodup hsub
    have herase : ((List.finRange n).erase x).length = n - 1 := by
      rw [List.length_erase_of_mem (List.mem_finRange x), List.length_finRange]
    have hlen_i : indices.length = n := by simp [indices, hlen]
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    omega
  have hsorted : indices.Pairwise (fun a b => KeyProof.le (key a) (key b)) := by
    apply pairwise_of_adj (R := fun a b => KeyProof.le (key a) (key b))
      (fun hab hbc => key_le_trans hab hbc)
    intro j x1 x2 hpos hx1 hx2
    have hj : j < ranked.val.length := by
      have := (List.getElem?_eq_some_iff.mp hx2).1
      simpa [indices] using this
    have hprev_get : ranked.val[j - 1]? = some ranked.val[j - 1] :=
      List.getElem?_eq_getElem (by omega)
    have hcur_get : ranked.val[j]? = some ranked.val[j] :=
      List.getElem?_eq_getElem hj
    have hle := hfacts.2.2 j ranked.val[j - 1] ranked.val[j] hpos hprev_get hcur_get
    have hb1 : ranked.val[j - 1].2.2.val < n := by
      have := hfacts.1 (j - 1) ranked.val[j - 1] hprev_get; omega
    have hb2 : ranked.val[j].2.2.val < n := by
      have := hfacts.1 j ranked.val[j] hcur_get; omega
    have hx1_eq : x1 = ⟨ranked.val[j - 1].2.2.val, hb1⟩ := by
      have : indices[j - 1]? = some ⟨ranked.val[j - 1].2.2.val, hb1⟩ := by
        simp [indices, show j - 1 < ranked.val.length by omega]
      exact Option.some.inj (hx1.symm.trans this)
    have hx2_eq : x2 = ⟨ranked.val[j].2.2.val, hb2⟩ := by
      have : indices[j]? = some ⟨ranked.val[j].2.2.val, hb2⟩ := by
        simp [indices, hj]
      exact Option.some.inj (hx2.symm.trans this)
    have h1 := aligned (j - 1) ranked.val[j - 1] hb1 hprev_get
    have h2 := aligned j ranked.val[j] hb2 hcur_get
    rw [hx1_eq, hx2_eq, ← h1, ← h2]
    exact hle
  exact ⟨key, calls, indices, hperm, hsorted⟩

/-! ## 3. NFA Role Isolation & Terminal Self-Loops (`closure::check_roles`) -/

private theorem has_full_loop_sound (row : Slice (closure.Edge × Usize)) (node : Usize)
    (h : closure.has_full_loop row node = .ok true) :
    (closure.Edge.Bytes core.num.U128.MAX, node) ∈ row.val := by
  have hdec : ∀ d (j : Usize), row.val.length - j.val = d →
      closure.has_full_loop_loop row node j = .ok true →
      (closure.Edge.Bytes core.num.U128.MAX, node) ∈ row.val := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j hd hrun
      rw [closure.has_full_loop_loop.eq_def] at hrun
      dsimp only at hrun
      split at hrun
      · rename_i hlt
        obtain ⟨⟨e, dst⟩, hget, hrun⟩ := bind_inv hrun
        have hmem : (e, dst) ∈ row.val := List.mem_of_getElem? (read_inv hget)
        change (if dst = node then _ else _) = _ at hrun
        split at hrun
        · rename_i hto
          subst hto
          cases e with
          | Bytes mask =>
            dsimp only at hrun
            split at hrun
            · rename_i hmax; subst hmax; exact hmem
            · obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
              exact ih (row.val.length - j1.val) (by have := next_inv hj1; scalar_tac) j1 rfl hrun
          | Always | Start | End =>
            dsimp only at hrun
            obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
            exact ih (row.val.length - j1.val) (by have := next_inv hj1; scalar_tac) j1 rfl hrun
        · obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
          exact ih (row.val.length - j1.val) (by have := next_inv hj1; scalar_tac) j1 rfl hrun
      · simp at hrun
  exact hdec row.val.length 0#usize (by simp) h

private theorem check_role_edge_sound {T0 T1 T2 : Type}
    {f0 : core.ops.function.Fn T0 Usize Bool}
    {f1 : core.ops.function.Fn T1 (Usize × Usize) Bool}
    {f2 : core.ops.function.Fn T2 Usize Bool}
    {c0 : T0} {c1 : T1} {c2 : T2} {roles : PruningProof.View Usize}
    (h0 : ∀ u b, f0.call c0 u = .ok b → (b = true ↔ roles.owner u = none))
    (h1 : ∀ u v b, f1.call c1 (u, v) = .ok b →
      (b = true → roles.owner u = roles.owner v))
    (h2 : ∀ u b, f2.call c2 u = .ok b → (b = true ↔ SubsetProof.exclusion roles u))
    {u v nc : Usize} {e : closure.Edge}
    (h : closure.check_role_edge f0 f1 f2 u e v nc c0 c1 c2 = .ok true) :
    (roles.owner u = none ∨ roles.owner u = roles.owner v) ∧
    (SubsetProof.exclusion roles v → RoleProof.Entry roles u v e) := by
  unfold closure.check_role_edge at h
  split at h
  · simp at h
  obtain ⟨b0, hb0, h⟩ := bind_inv h
  cases b0 with
  | true =>
    simp only [ite_true] at h
    have hunowned := (h0 u true hb0).mp rfl
    refine ⟨.inl hunowned, fun hex => ?_⟩
    obtain ⟨b1, hb1, h⟩ := bind_inv h
    have hb1t : b1 = true := by
      cases b1 with
      | true => rfl
      | false => exact absurd ((h2 v false hb1).mpr hex) (by decide)
    subst hb1t
    simp only [ite_true] at h
    cases e with
    | Start =>
      simp at h
      exact .start h
    | End => simp at h
    | Always =>
      obtain ⟨b2, hb2, h⟩ := bind_inv h
      cases b2 with
      | false => simp at h
      | true =>
        simp only [ite_true] at h
        exact .free (h1 u v true hb2 rfl) ((h2 u true h).mp rfl)
    | Bytes mask =>
      obtain ⟨b2, hb2, h⟩ := bind_inv h
      cases b2 with
      | false => simp at h
      | true =>
        simp only [ite_true] at h
        exact .byte (h1 u v true hb2 rfl) ((h2 u true h).mp rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := bind_inv h
    cases b1 with
    | false => simp at h
    | true =>
      simp only [ite_true] at h
      have hsame := h1 u v true hb1 rfl
      refine ⟨.inr hsame, fun hex => ?_⟩
      obtain ⟨b2, hb2, h⟩ := bind_inv h
      have hb2t : b2 = true := by
        cases b2 with
        | true => rfl
        | false => exact absurd ((h2 v false hb2).mpr hex) (by decide)
      subst hb2t
      simp only [ite_true] at h
      cases e with
      | Start =>
        simp at h
        exact .start h
      | End => simp at h
      | Always =>
        exact .free hsame ((h2 u true h).mp rfl)
      | Bytes mask =>
        exact .byte hsame ((h2 u true h).mp rfl)

private theorem check_role_row_loop_sound {T0 T1 T2 : Type}
    {f0 : core.ops.function.Fn T0 Usize Bool}
    {f1 : core.ops.function.Fn T1 (Usize × Usize) Bool}
    {f2 : core.ops.function.Fn T2 Usize Bool}
    {c0 : T0} {c1 : T1} {c2 : T2} {roles : PruningProof.View Usize}
    (h0 : ∀ u b, f0.call c0 u = .ok b → (b = true ↔ roles.owner u = none))
    (h1 : ∀ u v b, f1.call c1 (u, v) = .ok b →
      (b = true → roles.owner u = roles.owner v))
    (h2 : ∀ u b, f2.call c2 u = .ok b → (b = true ↔ SubsetProof.exclusion roles u))
    (u nc : Usize) (row : Slice (closure.Edge × Usize)) (j : Usize)
    (h : closure.check_role_row_loop f0 f1 f2 u row nc c0 c1 c2 j = .ok true) :
    ∀ k e v, j.val ≤ k → row.val[k]? = some (e, v) →
      (roles.owner u = none ∨ roles.owner u = roles.owner v) ∧
      (SubsetProof.exclusion roles v → RoleProof.Entry roles u v e) := by
  have hdec : ∀ d (j : Usize), row.val.length - j.val = d →
      closure.check_role_row_loop f0 f1 f2 u row nc c0 c1 c2 j = .ok true →
      ∀ k e v, j.val ≤ k → row.val[k]? = some (e, v) →
        (roles.owner u = none ∨ roles.owner u = roles.owner v) ∧
        (SubsetProof.exclusion roles v → RoleProof.Entry roles u v e) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j hd hrun k e v hjk hget
      have hk : k < row.val.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [closure.check_role_row_loop.eq_def] at hrun
      dsimp only at hrun
      have hlt : j < row.len := by simp [Slice.len]; omega
      simp only [ite_eq_left hlt] at hrun
      obtain ⟨⟨e', v'⟩, hget', hrun⟩ := bind_inv hrun
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      cases b with
      | false => simp at hrun
      | true =>
        simp only [ite_true] at hrun
        obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
        have hj1v : j1.val = j.val + 1 := next_inv hj1
        by_cases heq : k = j.val
        · subst heq
          have hpair : (e, v) = (e', v') := Option.some.inj (hget.symm.trans (read_inv hget'))
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact check_role_edge_sound h0 h1 h2 hb
        · exact ih (row.val.length - j1.val) (by omega) j1 rfl hrun k e v (by omega) hget
  exact hdec (row.val.length - j.val) j rfl h

private theorem check_roles_rows_loop_sound {T0 T1 T2 T3 : Type}
    {f0 : core.ops.function.Fn T0 Usize Bool}
    {f1 : core.ops.function.Fn T1 (Usize × Usize) Bool}
    {f2 : core.ops.function.Fn T2 Usize Bool}
    {f3 : core.ops.function.Fn T3 Usize Bool}
    {c0 : T0} {c1 : T1} {c2 : T2} {c3 : T3} {roles : PruningProof.View Usize}
    (h0 : ∀ u b, f0.call c0 u = .ok b → (b = true ↔ roles.owner u = none))
    (h1 : ∀ u v b, f1.call c1 (u, v) = .ok b →
      (b = true → roles.owner u = roles.owner v))
    (h2 : ∀ u b, f2.call c2 u = .ok b → (b = true ↔ SubsetProof.exclusion roles u))
    (h3 : ∀ u b, f3.call c3 u = .ok b → (b = true ↔ (roles.accept u ∨ roles.marker u)))
    (g : ClosureProof.Graph) (u : Usize)
    (h : closure.check_roles_rows_loop f0 f1 f2 f3 g c0 c1 c2 c3 u = .ok true) :
    ∀ (node : Usize) (row : alloc.vec.Vec (closure.Edge × Usize)),
      u.val ≤ node.val → g.val[node.val]? = some row →
      ((roles.accept node ∨ roles.marker node) →
        ArcAt g node node (.Bytes core.num.U128.MAX)) ∧
      ∀ e v, (e, v) ∈ row.val →
        (roles.owner node = none ∨ roles.owner node = roles.owner v) ∧
        (SubsetProof.exclusion roles v → RoleProof.Entry roles node v e) := by
  have hdec : ∀ d (u : Usize), g.val.length - u.val = d →
      closure.check_roles_rows_loop f0 f1 f2 f3 g c0 c1 c2 c3 u = .ok true →
      ∀ (node : Usize) (row : alloc.vec.Vec (closure.Edge × Usize)),
        u.val ≤ node.val → g.val[node.val]? = some row →
        ((roles.accept node ∨ roles.marker node) →
          ArcAt g node node (.Bytes core.num.U128.MAX)) ∧
        ∀ e v, (e, v) ∈ row.val →
          (roles.owner node = none ∨ roles.owner node = roles.owner v) ∧
          (SubsetProof.exclusion roles v → RoleProof.Entry roles node v e) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u hd hrun node row hle hget
      have hnode_lt : node.val < g.val.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [closure.check_roles_rows_loop.eq_def] at hrun
      dsimp only at hrun
      have hult : u < g.len := by simp [Slice.len]; omega
      simp only [ite_eq_left hult] at hrun
      obtain ⟨bt, hbt, hrun⟩ := bind_inv hrun
      cases bt with
      | true =>
        simp only [ite_true] at hrun
        obtain ⟨rv, hrv, hrun⟩ := bind_inv hrun
        obtain ⟨bloop, hbloop, hrun⟩ := bind_inv hrun
        cases bloop with
        | false => simp at hrun
        | true =>
          simp only [ite_true] at hrun
          obtain ⟨brow, hbrow, hrun⟩ := bind_inv hrun
          cases brow with
          | false => simp at hrun
          | true =>
            simp only [ite_true] at hrun
            obtain ⟨u1, hu1, hrun⟩ := bind_inv hrun
            have hu1v : u1.val = u.val + 1 := next_inv hu1
            by_cases heq : node = u
            · subst heq
              have hreq : row = rv := Option.some.inj (hget.symm.trans (read_inv hrv))
              subst hreq
              refine ⟨fun _ => ⟨row, hget, by simpa [alloc.vec.Vec.deref] using has_full_loop_sound (alloc.vec.Vec.deref row) node hbloop⟩, ?_⟩
              intro e v hmem
              obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
              exact check_role_row_loop_sound h0 h1 h2 node g.len (alloc.vec.Vec.deref row)
                0#usize hbrow k e v (by simp) (by simp [alloc.vec.Vec.deref, List.getElem?_eq_getElem hk, hkeq])
            · have hne : node.val ≠ u.val := fun hval => heq (UScalar.eq_of_val_eq hval)
              exact ih (g.val.length - u1.val) (by omega) u1 rfl hrun node row (by omega) hget
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨rv, hrv, hrun⟩ := bind_inv hrun
        obtain ⟨brow, hbrow, hrun⟩ := bind_inv hrun
        cases brow with
        | false => simp at hrun
        | true =>
          simp only [ite_true] at hrun
          obtain ⟨u1, hu1, hrun⟩ := bind_inv hrun
          have hu1v : u1.val = u.val + 1 := next_inv hu1
          by_cases heq : node = u
          · subst heq
            have hreq : row = rv := Option.some.inj (hget.symm.trans (read_inv hrv))
            subst hreq
            refine ⟨fun hterm => absurd ((h3 node false hbt).mpr hterm) (by decide), ?_⟩
            intro e v hmem
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
            exact check_role_row_loop_sound h0 h1 h2 node g.len (alloc.vec.Vec.deref row)
              0#usize hbrow k e v (by simp) (by simp [alloc.vec.Vec.deref, List.getElem?_eq_getElem hk, hkeq])
          · have hne : node.val ≠ u.val := fun hval => heq (UScalar.eq_of_val_eq hval)
            exact ih (g.val.length - u1.val) (by omega) u1 rfl hrun node row (by omega) hget
  exact hdec (g.val.length - u.val) u rfl h

/-- Discharges `RoleProof.Layout` and `SubsetProof.Edges` directly from a
    passing `closure::check_roles` call before determinization. -/
theorem check_roles_edges {T0 T1 T2 T3 : Type}
    {f0 : core.ops.function.Fn T0 Usize Bool}
    {f1 : core.ops.function.Fn T1 (Usize × Usize) Bool}
    {f2 : core.ops.function.Fn T2 Usize Bool}
    {f3 : core.ops.function.Fn T3 Usize Bool}
    {c0 : T0} {c1 : T1} {c2 : T2} {c3 : T3}
    {g : ClosureProof.Graph} {roles : PruningProof.View Usize}
    (h0 : ∀ u b, f0.call c0 u = .ok b → (b = true ↔ roles.owner u = none))
    (h1 : ∀ u v b, f1.call c1 (u, v) = .ok b →
      (b = true → roles.owner u = roles.owner v))
    (h2 : ∀ u b, f2.call c2 u = .ok b → (b = true ↔ SubsetProof.exclusion roles u))
    (h3 : ∀ u b, f3.call c3 u = .ok b → (b = true ↔ (roles.accept u ∨ roles.marker u)))
    (hbound : ∀ u, roles.accept u ∨ roles.marker u → u.val < g.val.length)
    (check : closure.check_roles f0 f1 f2 f3 g c0 c1 c2 c3 = .ok true) :
    RoleProof.Layout g roles ∧ SubsetProof.Edges g roles := by
  unfold closure.check_roles at check
  obtain ⟨empty, _, check⟩ := bind_inv check
  cases empty with
  | true => simp at check
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at check
    have hall := check_roles_rows_loop_sound h0 h1 h2 h3 g 0#usize check
    have hlayout : RoleProof.Layout g roles :=
      { owner := fun {u v e} arc => by
          obtain ⟨row, hget, hmem⟩ := arc
          exact ((hall u row (by simp) hget).2 e v hmem).1
        guard := fun {u v e} arc hex => by
          obtain ⟨row, hget, hmem⟩ := arc
          exact ((hall u row (by simp) hget).2 e v hmem).2 hex }
    have hloop : ∀ u, roles.accept u ∨ roles.marker u →
        ArcAt g u u (.Bytes core.num.U128.MAX) := by
      intro u hterm
      have hlt := hbound u hterm
      exact (hall u g.val[u.val] (by simp) (List.getElem?_eq_getElem hlt)).1 hterm
    exact ⟨hlayout, RoleProof.edges hlayout hloop⟩

/-! ## 4. NFA Byte-Class Equivalence (`closure::check_classes`) -/

private theorem check_repr_fixed_loop_sound (repr : Slice Usize) (b : Usize)
    (h : closure.check_repr_fixed_loop repr b = .ok true) :
    ∀ k, b.val ≤ k → k < 128 →
      ∃ r : Usize, repr.val[k]? = some r ∧ r.val ≤ k ∧ repr.val[r.val]? = some r := by
  have hdec : ∀ d (b : Usize), 128 - b.val = d →
      closure.check_repr_fixed_loop repr b = .ok true →
      ∀ k, b.val ≤ k → k < 128 →
        ∃ r : Usize, repr.val[k]? = some r ∧ r.val ≤ k ∧ repr.val[r.val]? = some r := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro b hd hrun k hbk hk
      rw [closure.check_repr_fixed_loop.eq_def] at hrun
      have hlt : b < 128#usize := by scalar_tac
      simp only [ite_eq_left hlt] at hrun
      obtain ⟨r, hr, hrun⟩ := bind_inv hrun
      split at hrun
      · simp at hrun
      rename_i hle
      obtain ⟨rr, hrr, hrun⟩ := bind_inv hrun
      split at hrun
      · simp at hrun
      rename_i hfix
      obtain ⟨b1, hb1, hrun⟩ := bind_inv hrun
      have hb1v : b1.val = b.val + 1 := next_inv hb1
      by_cases heq : k = b.val
      · subst heq
        have hrr_eq : rr = r := UScalar.eq_of_val_eq (by simpa using hfix)
        rw [hrr_eq] at hrr
        exact ⟨r, read_inv hr, by scalar_tac, read_inv hrr⟩
      · exact ih (128 - b1.val) (by omega) b1 rfl hrun k (by omega) hk
  exact hdec (128 - b.val) b rfl h

private theorem bit_eq_mask (k : Fin 128) (x : Usize) (hx : x.val = k.val)
    {m : U128} (hrun : closure.bit (UScalar.cast .U8 x) = .ok m) :
    m = TableProof.mask k := by
  have hu : (UScalar.cast .U8 x).val = k.val := by
    have hmod : (UScalar.cast .U8 x).val = x.val % 2 ^ 8 := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits]
      exact BitVec.toNat_setWidth _ _
    rw [hmod, hx]
    exact Nat.mod_eq_of_lt (by omega)
  have hpost := BitProof.bit (UScalar.cast .U8 x)
  rw [hrun, spec_ok, hu] at hpost
  have hlt : k.val < 128 := k.isLt
  apply UScalar.eq_of_val_eq
  rw [hpost]
  simp [hlt, TableProof.mask]

private theorem accepts_byte_eq {mask b : U128} {acc : Bool}
    (h : closure.accepts_byte mask b = .ok acc) :
    acc = ClosureProof.accepts b (.Bytes mask) := by
  unfold closure.accepts_byte at h
  simp only [lift, bind_ok, Result.ok.injEq] at h
  rw [← h]
  simp only [ClosureProof.accepts]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem check_mask_classes_loop_sound (m : U128) (repr : Slice Usize) (b : Usize)
    (h : closure.check_mask_classes_loop m repr b = .ok true) :
    ∀ (k : Fin 128), b.val ≤ k.val →
      ∀ (r : Fin 128), (∃ rv : Usize, repr.val[k.val]? = some rv ∧ rv.val = r.val) →
        ClosureProof.accepts (TableProof.mask k) (.Bytes m) =
        ClosureProof.accepts (TableProof.mask r) (.Bytes m) := by
  have hdec : ∀ d (b : Usize), 128 - b.val = d →
      closure.check_mask_classes_loop m repr b = .ok true →
      ∀ (k : Fin 128), b.val ≤ k.val →
        ∀ (r : Fin 128), (∃ rv : Usize, repr.val[k.val]? = some rv ∧ rv.val = r.val) →
          ClosureProof.accepts (TableProof.mask k) (.Bytes m) =
          ClosureProof.accepts (TableProof.mask r) (.Bytes m) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro b hd hrun k hbk r ⟨rv, hrv, hrv_eq⟩
      rw [closure.check_mask_classes_loop.eq_def] at hrun
      have hlt : b < 128#usize := by scalar_tac
      simp only [ite_eq_left hlt] at hrun
      obtain ⟨r', hr', hrun⟩ := bind_inv hrun
      obtain ⟨u1, hu1, hrun⟩ := bind_inv hrun
      obtain ⟨bit1, hbit1, hrun⟩ := bind_inv hrun
      obtain ⟨acc1, hacc1, hrun⟩ := bind_inv hrun
      obtain ⟨u2, hu2, hrun⟩ := bind_inv hrun
      obtain ⟨bit2, hbit2, hrun⟩ := bind_inv hrun
      obtain ⟨acc2, hacc2, hrun⟩ := bind_inv hrun
      split at hrun
      · simp at hrun
      rename_i hacc_eq
      obtain ⟨b3, hb3, hrun⟩ := bind_inv hrun
      have hb3v : b3.val = b.val + 1 := next_inv hb3
      by_cases heq : k.val = b.val
      · have hr_same : r' = rv := Option.some.inj ((read_inv hr').symm.trans (heq ▸ hrv))
        subst hr_same
        simp only [lift, Result.ok.injEq] at hu1 hu2
        subst hu1 hu2
        have hm1 : bit1 = TableProof.mask k := bit_eq_mask k b heq.symm hbit1
        have hm2 : bit2 = TableProof.mask r := bit_eq_mask r r' hrv_eq hbit2
        have ha1 := accepts_byte_eq hacc1
        have ha2 := accepts_byte_eq hacc2
        have hsame : acc1 = acc2 := by simpa using hacc_eq
        rw [← hm1, ← hm2, ← ha1, ← ha2, hsame]
      · exact ih (128 - b3.val) (by omega) b3 rfl hrun k (by omega) r ⟨rv, hrv, hrv_eq⟩
  exact hdec (128 - b.val) b rfl h

private theorem check_row_classes_loop_sound (row : Slice (closure.Edge × Usize))
    (repr : Slice Usize) (j : Usize)
    (h : closure.check_row_classes_loop row repr j = .ok true) :
    ∀ k m dst, j.val ≤ k → row.val[k]? = some (.Bytes m, dst) →
      ∀ (b r : Fin 128), (∃ rv : Usize, repr.val[b.val]? = some rv ∧ rv.val = r.val) →
        ClosureProof.accepts (TableProof.mask b) (.Bytes m) =
        ClosureProof.accepts (TableProof.mask r) (.Bytes m) := by
  have hdec : ∀ d (j : Usize), row.val.length - j.val = d →
      closure.check_row_classes_loop row repr j = .ok true →
      ∀ k m dst, j.val ≤ k → row.val[k]? = some (.Bytes m, dst) →
        ∀ (b r : Fin 128), (∃ rv : Usize, repr.val[b.val]? = some rv ∧ rv.val = r.val) →
          ClosureProof.accepts (TableProof.mask b) (.Bytes m) =
          ClosureProof.accepts (TableProof.mask r) (.Bytes m) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j hd hrun k m dst hjk hpair b r hrep
      have hk : k < row.val.length := (List.getElem?_eq_some_iff.mp hpair).1
      rw [closure.check_row_classes_loop.eq_def] at hrun
      dsimp only at hrun
      have hlt : j < row.len := by simp [Slice.len]; omega
      simp only [ite_eq_left hlt] at hrun
      obtain ⟨⟨e, dst'⟩, hget, hrun⟩ := bind_inv hrun
      cases e with
      | Always | Start | End =>
        obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
        by_cases heq : k = j.val
        · subst heq
          have hcontra := Option.some.inj (hpair.symm.trans (read_inv hget))
          cases hcontra
        · exact ih (row.val.length - j1.val) (by have := next_inv hj1; omega) j1 rfl hrun k m dst
            (by have := next_inv hj1; omega) hpair b r hrep
      | Bytes mask =>
        obtain ⟨ok, hok, hrun⟩ := bind_inv hrun
        cases ok with
        | false => simp at hrun
        | true =>
          simp only [ite_true] at hrun
          obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
          by_cases heq : k = j.val
          · subst heq
            have heqpair := Option.some.inj (hpair.symm.trans (read_inv hget))
            obtain ⟨hm, _⟩ := Prod.mk.inj heqpair
            injection hm with hmeq
            rw [hmeq]
            exact check_mask_classes_loop_sound mask repr 0#usize hok b (by simp) r hrep
          · exact ih (row.val.length - j1.val) (by have := next_inv hj1; omega) j1 rfl hrun k m dst
              (by have := next_inv hj1; omega) hpair b r hrep
  exact hdec (row.val.length - j.val) j rfl h

private theorem check_edges_classes_loop_sound (g : ClosureProof.Graph)
    (repr : Slice Usize) (u : Usize)
    (h : closure.check_edges_classes_loop g repr u = .ok true) :
    ∀ k row, u.val ≤ k → g.val[k]? = some row →
      ∀ m dst, (.Bytes m, dst) ∈ row.val →
        ∀ (b r : Fin 128), (∃ rv : Usize, repr.val[b.val]? = some rv ∧ rv.val = r.val) →
          ClosureProof.accepts (TableProof.mask b) (.Bytes m) =
          ClosureProof.accepts (TableProof.mask r) (.Bytes m) := by
  have hdec : ∀ d (u : Usize), g.val.length - u.val = d →
      closure.check_edges_classes_loop g repr u = .ok true →
      ∀ k row, u.val ≤ k → g.val[k]? = some row →
        ∀ m dst, (.Bytes m, dst) ∈ row.val →
          ∀ (b r : Fin 128), (∃ rv : Usize, repr.val[b.val]? = some rv ∧ rv.val = r.val) →
            ClosureProof.accepts (TableProof.mask b) (.Bytes m) =
            ClosureProof.accepts (TableProof.mask r) (.Bytes m) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u hd hrun k row huk hget m dst hmem b r hrep
      have hk : k < g.val.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [closure.check_edges_classes_loop.eq_def] at hrun
      dsimp only at hrun
      have hlt : u < g.len := by simp [Slice.len]; omega
      simp only [ite_eq_left hlt] at hrun
      obtain ⟨rv, hrv, hrun⟩ := bind_inv hrun
      obtain ⟨ok, hok, hrun⟩ := bind_inv hrun
      cases ok with
      | false => simp at hrun
      | true =>
        simp only [ite_true] at hrun
        obtain ⟨u1, hu1, hrun⟩ := bind_inv hrun
        by_cases heq : k = u.val
        · subst heq
          have hreq : row = rv := Option.some.inj (hget.symm.trans (read_inv hrv))
          subst hreq
          obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
          exact check_row_classes_loop_sound (alloc.vec.Vec.deref row) repr 0#usize hok idx m dst
            (by simp) (by simp [alloc.vec.Vec.deref, List.getElem?_eq_getElem hidx, hidx_eq]) b r hrep
        · exact ih (g.val.length - u1.val) (by have := next_inv hu1; omega) u1 rfl hrun k row
            (by have := next_inv hu1; omega) hget m dst hmem b r hrep
  exact hdec (g.val.length - u.val) u rfl h

/-- Discharges `BTreeSet` + `BTreeMap` byte-class collapsing in `automaton.rs`:
    every ASCII byte `b < 128` maps to a fixed-point representative `r ≤ b`
    that induces the exact same `ByteEdge` transitions on every subset of `g`. -/
theorem check_classes_sound {g : ClosureProof.Graph} {repr : Slice Usize}
    (check : closure.check_classes g repr = .ok true) :
    repr.val.length = 128 ∧
    ∀ b : Fin 128, ∃ r : Fin 128,
      (∃ rv : Usize, repr.val[b.val]? = some rv ∧ rv.val = r.val) ∧
      r.val ≤ b.val ∧
      (∃ rv : Usize, repr.val[r.val]? = some rv ∧ rv.val = r.val) ∧
      ∀ row ∈ g.val, ∀ m dst, (.Bytes m, dst) ∈ row.val →
        ClosureProof.accepts (TableProof.mask b) (.Bytes m) =
        ClosureProof.accepts (TableProof.mask r) (.Bytes m) := by
  unfold closure.check_classes at check
  dsimp only at check
  split at check
  · simp at check
  rename_i hlen
  have hlen128 : repr.val.length = 128 := by simpa using hlen
  obtain ⟨ok1, hok1, check⟩ := bind_inv check
  cases ok1 with
  | false => simp at check
  | true =>
    simp only [ite_true] at check
    refine ⟨hlen128, fun b => ?_⟩
    obtain ⟨rv, hrv, hle, hfix⟩ := check_repr_fixed_loop_sound repr 0#usize hok1 b.val (by simp) b.isLt
    let r : Fin 128 := ⟨rv.val, by omega⟩
    refine ⟨r, ⟨rv, hrv, rfl⟩, hle, ⟨rv, hfix, rfl⟩, fun row hrow m dst hmem => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrow
    exact check_edges_classes_loop_sound g repr 0#usize check k g.val[k] (by simp)
      (List.getElem?_eq_getElem hk) m dst hmem b r ⟨rv, hrv, rfl⟩

theorem check_classes_move {g : ClosureProof.Graph} {repr : Slice Usize}
    (check : closure.check_classes g repr = .ok true) (b : Fin 128) :
    ∃ r : Fin 128,
      (∃ rv : Usize, repr.val[b.val]? = some rv ∧ rv.val = r.val) ∧
      r.val ≤ b.val ∧
      SubsetProof.key (ClassesProof.masks g) (TableProof.mask b) =
      SubsetProof.key (ClassesProof.masks g) (TableProof.mask r) := by
  obtain ⟨_, hall⟩ := check_classes_sound check
  obtain ⟨r, hrep, hle, _, hacc⟩ := hall b
  refine ⟨r, hrep, hle, ?_⟩
  rw [ClassesProof.extracted, ClassesProof.extracted]
  congr 1
  apply List.map_congr_left
  intro m hm
  unfold ClassesProof.masks at hm
  obtain ⟨row, hrow, hfm⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨e, dst⟩, hmem, hsome⟩ := List.mem_filterMap.mp hfm
  cases e with
  | Bytes m' =>
    simp only [Option.some.injEq] at hsome
    subst hsome
    exact hacc row hrow m' dst hmem
  | Always | Start | End => simp at hsome

/-! ## 5. Backward Capture Liveness Invariant (`live::check_live`) -/

private theorem live_strictly_ascending_loop_sound (xs : Slice Usize) (bound : Usize) :
    ∀ d (i prev : Usize), xs.val.length - i.val = d →
      live.strictly_ascending_loop xs bound i prev = .ok true →
      (∀ k x, i.val ≤ k → xs.val[k]? = some x → x.val < bound.val) ∧
      (∀ k x, i.val ≤ k → xs.val[k]? = some x →
        (∀ y, i.val < k → xs.val[k - 1]? = some y → y.val < x.val) ∧
        (0 < i.val → k = i.val → prev.val < x.val)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i prev hd hrun
    rw [live.strictly_ascending_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      obtain ⟨x0, hx0, hrun⟩ := bind_inv hrun
      have hxi : xs.val[i.val]? = some x0 := read_inv hx0
      split at hrun
      · simp at hrun
      rename_i hbound
      have hxbound : x0.val < bound.val := by scalar_tac
      have step : (0 < i.val → prev.val < x0.val) ∧
          ∃ i2 : Usize, i2.val = i.val + 1 ∧
            live.strictly_ascending_loop xs bound i2 x0 = .ok true := by
        split at hrun
        · rename_i hpos
          split at hrun
          · simp at hrun
          rename_i hgt
          obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
          exact ⟨fun _ => by scalar_tac, i2, next_inv hi2, hrun⟩
        · rename_i hzero
          obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
          exact ⟨fun hpos => by scalar_tac, i2, next_inv hi2, hrun⟩
      obtain ⟨hprev_lt, i2, hi2v, hrun2⟩ := step
      have hrec := ih (xs.val.length - i2.val) (by scalar_tac) i2 x0 rfl hrun2
      refine ⟨?_, ?_⟩
      · intro k x hge hx
        by_cases hki : k = i.val
        · subst hki
          have : x = x0 := Option.some.inj (hx.symm.trans hxi)
          subst this; exact hxbound
        · exact hrec.1 k x (by omega) hx
      · intro k x hge hx
        refine ⟨fun y hgt hy => ?_, fun hpos hki => ?_⟩
        · by_cases hki2 : k = i.val + 1
          · subst hki2
            have hy0 : y = x0 := Option.some.inj (hy.symm.trans (by simpa using hxi))
            subst hy0
            exact (hrec.2 (i.val + 1) x (by omega) hx).2 (by omega) (by omega)
          · exact (hrec.2 k x (by omega) hx).1 y (by omega) hy
        · subst hki
          have : x = x0 := Option.some.inj (hx.symm.trans hxi)
          subst this; exact hprev_lt hpos
    · simp at hrun
      exact ⟨fun k x hge hx => by have := (List.getElem?_eq_some_iff.mp hx).1; scalar_tac,
             fun k x hge hx => by have := (List.getElem?_eq_some_iff.mp hx).1; scalar_tac⟩

theorem live_strictly_ascending_sound {xs : Slice Usize} {bound : Usize}
    (h : live.strictly_ascending xs bound = .ok true) :
    StrictlyAscending xs ∧ ∀ x ∈ xs.val, x.val < bound.val := by
  have hall := live_strictly_ascending_loop_sound xs bound xs.val.length 0#usize 0#usize (by simp) h
  refine ⟨?_, ?_⟩
  · intro a b x y hab hx hy
    have hb : b < xs.val.length := (List.getElem?_eq_some_iff.mp hy).1
    induction b generalizing y with
    | zero => omega
    | succ b ih =>
      have hprev_get : xs.val[b]? = some xs.val[b] := List.getElem?_eq_getElem (by omega)
      have hstep : xs.val[b].val < y.val :=
        (hall.2 (b + 1) y (by simp) hy).1 xs.val[b] (by simp) hprev_get
      by_cases hprev : a = b
      · subst hprev
        have : x = xs.val[a] := Option.some.inj (hx.symm.trans hprev_get)
        subst this; exact hstep
      · exact Nat.lt_trans (ih xs.val[b] (by omega) hprev_get (by omega)) hstep
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hall.1 k xs.val[k] (by simp) (List.getElem?_eq_getElem hk)

theorem live_contains_sorted_sound {xs : Slice Usize} {target : Usize}
    (h : live.contains_sorted xs target = .ok true) : target ∈ xs.val := by
  have hdec : ∀ d (i : Usize), xs.val.length - i.val = d →
      live.contains_sorted_loop xs target i = .ok true → target ∈ xs.val := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hd hrun
      rw [live.contains_sorted_loop.eq_def] at hrun
      dsimp only at hrun
      split at hrun
      · rename_i hlt
        obtain ⟨x, hx, hrun⟩ := bind_inv hrun
        split at hrun
        · rename_i heq; subst heq; exact List.mem_of_getElem? (read_inv hx)
        · split at hrun
          · simp at hrun
          · obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
            exact ih (xs.val.length - i2.val) (by have := next_inv hi2; scalar_tac) i2 rfl hrun
      · simp at hrun
  exact hdec xs.val.length 0#usize (by simp) h

theorem live_subset_sorted_loop_sound (sub sup : Slice Usize) :
    ∀ d (i j : Usize), (sub.val.length - i.val) + (sup.val.length - j.val) = d →
      live.subset_sorted_loop sub sup i j = .ok true →
      List.Sublist (sub.val.drop i.val) (sup.val.drop j.val) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hd hrun
    rw [live.subset_sorted_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hi
      split at hrun
      · simp at hrun
      rename_i hj
      obtain ⟨vsup, hvsup, hrun⟩ := bind_inv hrun
      obtain ⟨vsub, hvsub, hrun⟩ := bind_inv hrun
      have hi_lt : i.val < sub.val.length := by scalar_tac
      have hj_lt : j.val < sup.val.length := by scalar_tac
      have hdrop_sub : sub.val.drop i.val = vsub :: sub.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi_lt]
        have : sub.val[i.val] = vsub :=
          Option.some.inj (by rw [← read_inv hvsub, List.getElem?_eq_getElem hi_lt])
        rw [this]
      have hdrop_sup : sup.val.drop j.val = vsup :: sup.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hj_lt]
        have : sup.val[j.val] = vsup :=
          Option.some.inj (by rw [← read_inv hvsup, List.getElem?_eq_getElem hj_lt])
        rw [this]
      split at hrun
      · rename_i heq
        subst heq
        obtain ⟨i5, hi5, hrun⟩ := bind_inv hrun
        obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
        have hi5v : i5.val = i.val + 1 := next_inv hi5
        have hj1v : j1.val = j.val + 1 := next_inv hj1
        have htail := ih ((sub.val.length - i5.val) + (sup.val.length - j1.val))
          (by omega) i5 j1 rfl hrun
        rw [hdrop_sub, hdrop_sup, ← hi5v, ← hj1v]
        exact List.Sublist.cons_cons vsup htail
      · split at hrun
        · obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
          have hj1v : j1.val = j.val + 1 := next_inv hj1
          have htail := ih ((sub.val.length - i.val) + (sup.val.length - j1.val))
            (by omega) i j1 rfl hrun
          rw [hdrop_sup, ← hj1v]
          exact List.Sublist.cons vsup htail
        · simp at hrun
    · have : sub.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      rw [this]
      exact List.nil_sublist _

theorem live_subset_sorted_sublist {sub sup : Slice Usize}
    (h : live.subset_sorted sub sup = .ok true) : sub.val.Sublist sup.val := by
  simpa using live_subset_sorted_loop_sound sub sup _ 0#usize 0#usize rfl h

private theorem check_live_edges_loop_sound {T0 : Type}
    {f0 : core.ops.function.Fn T0 (Usize × Usize) Usize} {next : T0}
    (sets : Slice (alloc.vec.Vec Usize)) (q k : Usize)
    (h : live.check_live_edges_loop f0 sets q next k = .ok true) :
    ∀ (c : Usize), k.val ≤ c.val → c.val < 94 →
      ∃ dst : Usize, f0.call next (q, c) = .ok dst ∧ dst.val < sets.val.length ∧
        ∀ vq vdst, sets.val[q.val]? = some vq → sets.val[dst.val]? = some vdst →
          vdst.val.Sublist vq.val := by
  have hdec : ∀ d (k : Usize), 94 - k.val = d →
      live.check_live_edges_loop f0 sets q next k = .ok true →
      ∀ (c : Usize), k.val ≤ c.val → c.val < 94 →
        ∃ dst : Usize, f0.call next (q, c) = .ok dst ∧ dst.val < sets.val.length ∧
          ∀ vq vdst, sets.val[q.val]? = some vq → sets.val[dst.val]? = some vdst →
            vdst.val.Sublist vq.val := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k hd hrun c hkc hc
      rw [live.check_live_edges_loop.eq_def] at hrun
      have hlt : k < 94#usize := by scalar_tac
      simp only [ite_eq_left hlt] at hrun
      obtain ⟨dst, hdst, hrun⟩ := bind_inv hrun
      split at hrun
      · simp at hrun
      rename_i hdst_lt
      obtain ⟨vd, hvd, hrun⟩ := bind_inv hrun
      obtain ⟨vq, hvq, hrun⟩ := bind_inv hrun
      obtain ⟨ok, hok, hrun⟩ := bind_inv hrun
      cases ok with
      | false => simp at hrun
      | true =>
        simp only [ite_true] at hrun
        obtain ⟨k1, hk1, hrun⟩ := bind_inv hrun
        by_cases heq : c = k
        · subst heq
          refine ⟨dst, hdst, by scalar_tac, fun vq' vdst' hq' hd' => ?_⟩
          have h1 : vq' = vq := Option.some.inj (hq'.symm.trans (read_inv hvq))
          have h2 : vdst' = vd := Option.some.inj (hd'.symm.trans (read_inv hvd))
          subst h1 h2
          simpa [alloc.vec.Vec.deref] using live_subset_sorted_sublist hok
        · have hne : c.val ≠ k.val := fun hv => heq (UScalar.eq_of_val_eq hv)
          exact ih (94 - k1.val) (by have := next_inv hk1; omega) k1 rfl hrun c
            (by have := next_inv hk1; omega) hc
  exact hdec (94 - k.val) k rfl h

/-- Universal invariants extracted from `live::check_live` for any DFA view. -/
structure LiveInvariant (sets : Slice (alloc.vec.Vec Usize)) (planCount : Nat)
    (winOf : Usize → Option U32) (usesOf : Usize → Bool)
    (stepOf : Usize → Usize → Usize) : Prop where
  nonempty : 0 < sets.val.length
  ascending : ∀ (q : Nat) (vq : alloc.vec.Vec Usize), sets.val[q]? = some vq →
    StrictlyAscending (alloc.vec.Vec.deref vq) ∧ ∀ x ∈ vq.val, x.val < planCount
  seed : ∀ (q : Usize) (vq : alloc.vec.Vec Usize) (id : U32), sets.val[q.val]? = some vq →
    winOf q = some id →
    (UScalar.cast .Usize id).val < planCount ∧
    (usesOf (UScalar.cast .Usize id) = true → UScalar.cast .Usize id ∈ vq.val)
  back : ∀ (q : Usize) (vq : alloc.vec.Vec Usize) (k : Usize), sets.val[q.val]? = some vq → k.val < 94 →
    (stepOf q k).val < sets.val.length ∧
    ∀ vdst, sets.val[(stepOf q k).val]? = some vdst → vdst.val.Sublist vq.val

private theorem check_live_rows_loop_sound {T0 T1 T2 : Type}
    {f0 : core.ops.function.Fn T0 Usize (Option U32)}
    {f1 : core.ops.function.Fn T1 Usize Bool}
    {f2 : core.ops.function.Fn T2 (Usize × Usize) Usize}
    {c0 : T0} {c1 : T1} {c2 : T2}
    {winOf : Usize → Option U32} {usesOf : Usize → Bool} {stepOf : Usize → Usize → Usize}
    (h0 : ∀ q w, f0.call c0 q = .ok w → w = winOf q)
    (h1 : ∀ r b, f1.call c1 r = .ok b → b = usesOf r)
    (h2 : ∀ q k d, f2.call c2 (q, k) = .ok d → d = stepOf q k)
    (sets : Slice (alloc.vec.Vec Usize)) (planCount : Usize) (q : Usize)
    (h : live.check_live_rows_loop f0 f1 f2 sets planCount c0 c1 c2 q = .ok true) :
    ∀ (s : Usize) vq, q.val ≤ s.val → sets.val[s.val]? = some vq →
      (StrictlyAscending (alloc.vec.Vec.deref vq) ∧ ∀ x ∈ vq.val, x.val < planCount.val) ∧
      (∀ id, winOf s = some id →
        (UScalar.cast .Usize id).val < planCount.val ∧
        (usesOf (UScalar.cast .Usize id) = true → UScalar.cast .Usize id ∈ vq.val)) ∧
      (∀ k : Usize, k.val < 94 →
        (stepOf s k).val < sets.val.length ∧
        ∀ vdst, sets.val[(stepOf s k).val]? = some vdst → vdst.val.Sublist vq.val) := by
  have hdec : ∀ d (q : Usize), sets.val.length - q.val = d →
      live.check_live_rows_loop f0 f1 f2 sets planCount c0 c1 c2 q = .ok true →
      ∀ (s : Usize) vq, q.val ≤ s.val → sets.val[s.val]? = some vq →
        (StrictlyAscending (alloc.vec.Vec.deref vq) ∧ ∀ x ∈ vq.val, x.val < planCount.val) ∧
        (∀ id, winOf s = some id →
          (UScalar.cast .Usize id).val < planCount.val ∧
          (usesOf (UScalar.cast .Usize id) = true → UScalar.cast .Usize id ∈ vq.val)) ∧
        (∀ k : Usize, k.val < 94 →
          (stepOf s k).val < sets.val.length ∧
          ∀ vdst, sets.val[(stepOf s k).val]? = some vdst → vdst.val.Sublist vq.val) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro q hd hrun s vq hqs hsget
      have hs_lt : s.val < sets.val.length := (List.getElem?_eq_some_iff.mp hsget).1
      rw [live.check_live_rows_loop.eq_def] at hrun
      dsimp only at hrun
      have hqlt : q < sets.len := by simp [Slice.len]; omega
      simp only [ite_eq_left hqlt] at hrun
      obtain ⟨vs, hvs, hrun⟩ := bind_inv hrun
      obtain ⟨basc, hbasc, hrun⟩ := bind_inv hrun
      cases basc with
      | false => simp at hrun
      | true =>
        simp only [ite_true] at hrun
        obtain ⟨wo, hwo, hrun⟩ := bind_inv hrun
        have hwo_eq := h0 q wo hwo
        cases wo with
        | none =>
          dsimp only at hrun
          obtain ⟨bed, hbed, hrun⟩ := bind_inv hrun
          cases bed with
          | false => simp at hrun
          | true =>
            simp only [ite_true] at hrun
            obtain ⟨q1, hq1, hrun⟩ := bind_inv hrun
            by_cases heq : s = q
            · subst heq
              have hveq : vq = vs := Option.some.inj (hsget.symm.trans (read_inv hvs))
              subst hveq
              have hasc := live_strictly_ascending_sound hbasc
              refine ⟨⟨hasc.1, fun x hx => hasc.2 x (by simpa [alloc.vec.Vec.deref] using hx)⟩,
                      ?_, fun k hk => ?_⟩
              · intro id hwin
                rw [← hwo_eq] at hwin
                cases hwin
              · obtain ⟨dst, hdst, hdst_lt, hsub⟩ :=
                  check_live_edges_loop_sound sets s 0#usize hbed k (by simp) hk
                have hdeq := h2 s k dst hdst
                subst hdeq
                exact ⟨hdst_lt, fun vdst hvd => hsub vq vdst hsget hvd⟩
            · have hne : s.val ≠ q.val := fun hv => heq (UScalar.eq_of_val_eq hv)
              exact ih (sets.val.length - q1.val) (by have := next_inv hq1; omega) q1 rfl hrun s vq
                (by have := next_inv hq1; omega) hsget
        | some id =>
          dsimp only at hrun
          obtain ⟨r, hr, hrun⟩ := bind_inv hrun
          simp only [lift, Result.ok.injEq] at hr
          subst hr
          split at hrun
          · simp at hrun
          rename_i hr_lt
          obtain ⟨buse, hbuse, hrun⟩ := bind_inv hrun
          have huse_eq := h1 (UScalar.cast .Usize id) buse hbuse
          cases buse with
          | true =>
            simp only [ite_true] at hrun
            obtain ⟨bmem, hbmem, hrun⟩ := bind_inv hrun
            cases bmem with
            | false => simp at hrun
            | true =>
              simp only [ite_true] at hrun
              obtain ⟨bed, hbed, hrun⟩ := bind_inv hrun
              cases bed with
              | false => simp at hrun
              | true =>
                simp only [ite_true] at hrun
                obtain ⟨q1, hq1, hrun⟩ := bind_inv hrun
                by_cases heq : s = q
                · subst heq
                  have hveq : vq = vs := Option.some.inj (hsget.symm.trans (read_inv hvs))
                  subst hveq
                  have hasc := live_strictly_ascending_sound hbasc
                  refine ⟨⟨hasc.1, fun x hx => hasc.2 x (by simpa [alloc.vec.Vec.deref] using hx)⟩,
                          fun id' hwin => ?_, fun k hk => ?_⟩
                  · have hid_eq : id' = id := Option.some.inj (hwin.symm.trans hwo_eq.symm)
                    subst hid_eq
                    exact ⟨by scalar_tac, fun _ => by simpa [alloc.vec.Vec.deref] using live_contains_sorted_sound hbmem⟩
                  · obtain ⟨dst, hdst, hdst_lt, hsub⟩ :=
                      check_live_edges_loop_sound sets s 0#usize hbed k (by simp) hk
                    have hdeq := h2 s k dst hdst
                    subst hdeq
                    exact ⟨hdst_lt, fun vdst hvd => hsub vq vdst hsget hvd⟩
                · have hne : s.val ≠ q.val := fun hv => heq (UScalar.eq_of_val_eq hv)
                  exact ih (sets.val.length - q1.val) (by have := next_inv hq1; omega) q1 rfl hrun s vq
                    (by have := next_inv hq1; omega) hsget
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨bed, hbed, hrun⟩ := bind_inv hrun
            cases bed with
            | false => simp at hrun
            | true =>
              simp only [ite_true] at hrun
              obtain ⟨q1, hq1, hrun⟩ := bind_inv hrun
              by_cases heq : s = q
              · subst heq
                have hveq : vq = vs := Option.some.inj (hsget.symm.trans (read_inv hvs))
                subst hveq
                have hasc := live_strictly_ascending_sound hbasc
                refine ⟨⟨hasc.1, fun x hx => hasc.2 x (by simpa [alloc.vec.Vec.deref] using hx)⟩,
                        fun id' hwin => ?_, fun k hk => ?_⟩
                · have hid_eq : id' = id := Option.some.inj (hwin.symm.trans hwo_eq.symm)
                  subst hid_eq
                  exact ⟨by scalar_tac, fun htrue => by rw [← huse_eq] at htrue; cases htrue⟩
                · obtain ⟨dst, hdst, hdst_lt, hsub⟩ :=
                    check_live_edges_loop_sound sets s 0#usize hbed k (by simp) hk
                  have hdeq := h2 s k dst hdst
                  subst hdeq
                  exact ⟨hdst_lt, fun vdst hvd => hsub vq vdst hsget hvd⟩
              · have hne : s.val ≠ q.val := fun hv => heq (UScalar.eq_of_val_eq hv)
                exact ih (sets.val.length - q1.val) (by have := next_inv hq1; omega) q1 rfl hrun s vq
                  (by have := next_inv hq1; omega) hsget
  exact hdec (sets.val.length - q.val) q rfl h

theorem check_live_sound {T0 T1 T2 : Type}
    {f0 : core.ops.function.Fn T0 Usize (Option U32)}
    {f1 : core.ops.function.Fn T1 Usize Bool}
    {f2 : core.ops.function.Fn T2 (Usize × Usize) Usize}
    {c0 : T0} {c1 : T1} {c2 : T2}
    {winOf : Usize → Option U32} {usesOf : Usize → Bool} {stepOf : Usize → Usize → Usize}
    (h0 : ∀ q w, f0.call c0 q = .ok w → w = winOf q)
    (h1 : ∀ r b, f1.call c1 r = .ok b → b = usesOf r)
    (h2 : ∀ q k d, f2.call c2 (q, k) = .ok d → d = stepOf q k)
    {sets : Slice (alloc.vec.Vec Usize)} {planCount : Usize}
    (check : live.check_live f0 f1 f2 sets planCount c0 c1 c2 = .ok true) :
    LiveInvariant sets planCount.val winOf usesOf stepOf := by
  unfold live.check_live at check
  obtain ⟨empty, hempty, check⟩ := bind_inv check
  cases empty with
  | true => simp at check
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at check
    have hne : 0 < sets.val.length := by
      have := is_empty_inv hempty
      cases hnil : sets.val with
      | nil => simp [hnil] at this
      | cons _ _ => simp
    have hall := check_live_rows_loop_sound h0 h1 h2 sets planCount 0#usize check
    refine ⟨hne, ?_, ?_, ?_⟩
    · intro q vq hget
      have hlt : q < sets.val.length := (List.getElem?_eq_some_iff.mp hget).1
      let qu : Usize := Usize.ofNatCore q (by have := sets.property; scalar_tac)
      have hqu : qu.val = q := rfl
      exact (hall qu vq (by simp) (by simpa [hqu] using hget)).1
    · intro q vq id hget hwin
      exact (hall q vq (by simp) hget).2.1 id hwin
    · intro q vq k hget hk
      exact (hall q vq (by simp) hget).2.2 k hk

/-- Discharges `PlainProof.NoTags` directly from `live::check_live` when
    `sets[0]` is empty — no `ReverseProof`, `Schedule`, or `LiveProof.propagate`
    needed. -/
def check_live_no_tags {n : Nat} {rules : Rules n} {S : Type}
    {v : View S (Option U32)} {rows : Slice S}
    {sets : Slice (alloc.vec.Vec Usize)} {planCount : Nat}
    {winOf : Usize → Option U32} {usesOf : Usize → Bool} {stepOf : Usize → Usize → Usize}
    (inv : LiveInvariant sets planCount winOf usesOf stepOf)
    (hlen : sets.val.length = rows.val.length)
    (hwin : ∀ (q : Usize) a, rows.val[q.val]? = some a → winOf q = v.output a)
    (huses : ∀ (i : Fin n) (r : Usize), r.val = i.val →
      (rules i).matcher.groups ≠ [] → usesOf r = true)
    (hstep : ∀ (q : Usize) a, rows.val[q.val]? = some a → ∀ (b : UInt8), Path.graphic b →
      stepOf q (column 33 b) = (v.edge a (column 0 b)).1)
    (hroot : ∀ v0, sets.val[0]? = some v0 → v0.val = []) :
    PlainProof.NoTags rules v rows where
  live q i := ∃ vq, sets.val[q.val]? = some vq ∧ ∃ x ∈ vq.val, x.val = i.val
  root i := by
    rintro ⟨v0, hget, x, hmem, _⟩
    rw [hroot v0 hget] at hmem
    cases hmem
  seed q a hget i hwo hgroups := by
    have hlt : q.val < sets.val.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hget).1
    obtain ⟨id, hid_eq, hid_val⟩ : ∃ id : U32, v.output a = some id ∧ id.val = i.val := by
      cases h : v.output a with
      | none => simp [h] at hwo
      | some id => simp [h] at hwo; exact ⟨id, rfl, hwo⟩
    have hcast : (UScalar.cast .Usize id).val = i.val := by
      rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
      · exact hid_val
      · simp [UScalarTy.numBits]
    have hvq : sets.val[q.val]? = some sets.val[q.val] := List.getElem?_eq_getElem hlt
    have hseed := inv.seed q sets.val[q.val] id hvq ((hwin q a hget).trans hid_eq)
    exact ⟨sets.val[q.val], hvq, UScalar.cast .Usize id,
      hseed.2 (huses i (UScalar.cast .Usize id) hcast hgroups), hcast⟩
  back q a hget b hb i := by
    rintro ⟨vdst, hvdst, x, hmem, hxv⟩
    have hlt : q.val < sets.val.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hget).1
    have hvq : sets.val[q.val]? = some sets.val[q.val] := List.getElem?_eq_getElem hlt
    have hk : (column 33 b).val < 94 := by
      simp [Path.graphic, UInt8.le_iff_toNat_le] at hb
      simp [column]; omega
    have hback := inv.back q sets.val[q.val] (column 33 b) hvq hk
    rw [hstep q a hget b hb] at hback
    exact ⟨sets.val[q.val], hvq, x, (hback.2 vdst hvdst).subset hmem, hxv⟩

#print axioms is_strictly_ascending_sound
#print axioms contains_sorted_true
#print axioms contains_sorted_iff
#print axioms check_sorted_set_perm
#print axioms check_rank_order_sorted
#print axioms check_roles_edges
#print axioms check_classes_sound
#print axioms check_classes_move
#print axioms live_strictly_ascending_sound
#print axioms live_contains_sorted_sound
#print axioms live_subset_sorted_sublist
#print axioms check_live_sound
#print axioms check_live_no_tags

end GateStudy.DriverCheckProof
