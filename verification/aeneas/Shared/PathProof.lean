import Spec.Path
import Loops
import Path

/-!
# Daemon Path Canonicalizer Equivalence Proof

Exact soundness and completeness proof for the production daemon path
canonicalizer `src/routing/path.rs::canon_bytes` against Tier-0
`Spec.Path.canon` (Step 6d).

For every byte slice `input` on which `path::canon_bytes` terminates without
overflow, `canon_bytes_eq` proves that the Rust output (including `none`
rejections) agrees identically with `Spec.Path.canon`, and
`canon_bytes_canonical` derives `Spec.Path.Canonical`, `Spec.Path.shape`, and
`Spec.Path.graphic` directly from `Spec.Path.canonical_of_success`.
-/

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.Spec

namespace GateStudy.PathProof

/-- Convert an Aeneas `U8` byte to a Lean `UInt8`. -/
def toByte (b : U8) : UInt8 := UInt8.ofNat b.val

/-- Convert a list of Aeneas `U8` bytes to `Spec.Path.Bytes`. -/
def toBytes (xs : List U8) : Path.Bytes := xs.map toByte

private theorem toByte_toNat (b : U8) : (toByte b).toNat = b.val := by
  unfold toByte
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt b.bv.isLt

private theorem toByte_eq_iff {a b : U8} : toByte a = toByte b ↔ a = b := by
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    have := congrArg UInt8.toNat h
    rwa [toByte_toNat, toByte_toNat] at this
  · intro h; subst h; rfl

/-! ## 1. Arithmetic & Vec Helpers -/

private theorem usize_sub_inv {x y z : Usize} (h : (x - y : Result Usize) = .ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  change UScalar.sub x y = .ok z at h
  unfold UScalar.sub at h
  split at h
  · simp at h
  · simp at h
    subst z
    refine ⟨by scalar_tac, ?_⟩
    change (BitVec.ofNat System.Platform.numBits (x.val - y.val)).toNat = x.val - y.val
    rw [BitVec.toNat_ofNat]
    have hx := x.bv.isLt
    change x.val < 2 ^ System.Platform.numBits at hx
    exact Nat.mod_eq_of_lt (by omega)

private theorem u8_add_ok {a b : U8} (h : a.val + b.val < 256) :
    ∃ r : U8, (a + b : Result U8) = .ok r ∧ r.val = a.val + b.val := by
  have hlt : a.val + b.val < 2 ^ UScalarTy.U8.numBits := by simpa [UScalarTy.numBits] using h
  refine ⟨UScalar.ofNatCore (a.val + b.val) hlt, ?_, rfl⟩
  change UScalar.add a b = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp [UScalarTy.numBits, h]

private theorem u8_sub_ok {a b : U8} (h : b.val ≤ a.val) :
    ∃ r : U8, (a - b : Result U8) = .ok r ∧ r.val = a.val - b.val := by
  have ha : a.val < 256 := a.bv.isLt
  refine ⟨⟨BitVec.ofNat 8 (a.val - b.val)⟩, ?_, ?_⟩
  · change UScalar.sub a b = _
    unfold UScalar.sub
    simp [show ¬(a.val < b.val) by omega]
  · change (BitVec.ofNat 8 (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

private theorem u8_mul_inv {x y z : U8} (h : (x * y : Result U8) = .ok z) :
    z.val = x.val * y.val := by
  change UScalar.mul x y = .ok z at h
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt at h
  split at h
  · simp at h
    subst z
    rfl
  · simp at h

private theorem u8_add_inv {x y z : U8} (h : (x + y : Result U8) = .ok z) :
    z.val = x.val + y.val := by
  change UScalar.add x y = .ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h
  · simp at h
    subst z
    rfl
  · simp at h

private theorem u8_div_inv {x y z : U8} (h : (x / y : Result U8) = .ok z) :
    y.val ≠ 0 ∧ z.val = x.val / y.val := by
  change UScalar.div x y = .ok z at h
  unfold UScalar.div at h
  split at h
  · rename_i hnz
    simp at h
    subst z
    refine ⟨by intro h0; have : y = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0); subst this; simp at hnz, ?_⟩
    change (x.bv / y.bv).toNat = x.val / y.val
    exact BitVec.toNat_udiv
  · simp at h

private theorem u8_rem_inv {x y z : U8} (h : (x % y : Result U8) = .ok z) :
    y.val ≠ 0 ∧ z.val = x.val % y.val := by
  change UScalar.rem x y = .ok z at h
  unfold UScalar.rem at h
  split at h
  · rename_i hnz
    simp at h
    subst z
    refine ⟨by intro h0; simp [h0] at hnz, ?_⟩
    change (x.bv % y.bv).toNat = x.val % y.val
    exact BitVec.toNat_umod
  · simp at h

private theorem vec_push_inv {T : Type} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = .ok v') :
    v'.val = v.val ++ [x] := by
  have hlt : v.val.length < Usize.max := by
    have h' := h
    unfold alloc.vec.Vec.push at h'
    dsimp only at h'
    split at h'
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      rcases hc with h32 | hus <;> scalar_tac
    · simp at h'
  have hsp := alloc.vec.Vec.push_spec v x hlt
  rw [h, WP.spec_ok] at hsp
  exact hsp

private theorem slice_is_empty_inv {T : Type} {s : Slice T} {b : Bool}
    (h : core.slice.Slice.is_empty s = .ok b) :
    b = true ↔ s.val.length = 0 := by
  unfold core.slice.Slice.is_empty at h
  simp only [Result.ok.injEq] at h
  subst b
  simp

/-! ## 2. Byte-Predicate Equivalence (`hex_upper`, `hex_digit`, `is_unreserved`, `is_plain`, `is_encoded`) -/

private theorem hex_upper_spec (n : U8) (hn : n.val < 16) :
    ∃ b, path.hex_upper n = .ok b ∧ toByte b = Path.hex n.val := by
  unfold path.hex_upper Path.hex
  split
  · rename_i hlt
    have hlt' : n.val < 10 := by scalar_tac
    obtain ⟨r, hr, hrv⟩ := u8_add_ok (a := n) (b := 48#u8) (by simp; omega)
    refine ⟨r, hr, ?_⟩
    simp only [hlt', ↓reduceIte, toByte, hrv, show (48#u8).val = 48 from rfl]
  · rename_i hge
    have hge' : ¬(n.val < 10) := by scalar_tac
    obtain ⟨r, hr, hrv⟩ := u8_add_ok (a := n) (b := 55#u8) (by simp; omega)
    refine ⟨r, hr, ?_⟩
    simp only [hge', ↓reduceIte, toByte, hrv, show (55#u8).val = 55 from rfl]

private theorem hex_digit_spec (c : U8) :
    ∃ r, path.hex_digit c = .ok r ∧ r.map UScalar.val = Path.digit (toByte c) := by
  unfold path.hex_digit Path.digit
  rw [toByte_toNat]
  by_cases h1 : 48 ≤ c.val ∧ c.val ≤ 57
  · have hg : c ≥ 48#u8 := by scalar_tac
    have hl : c ≤ 57#u8 := by scalar_tac
    obtain ⟨r, hr, hrv⟩ := u8_sub_ok (a := c) (b := 48#u8) (by simp; omega)
    simp only [hg, hl, ↓reduceIte, hr, bind_ok, h1, and_self]
    exact ⟨some r, rfl, by simp [hrv]⟩
  · by_cases h2 : 65 ≤ c.val ∧ c.val ≤ 70
    · have hg1 : c ≥ 48#u8 := by scalar_tac
      have hl1 : ¬(c ≤ 57#u8) := by scalar_tac
      have hg2 : c ≥ 65#u8 := by scalar_tac
      have hl2 : c ≤ 70#u8 := by scalar_tac
      obtain ⟨r, hr, hrv⟩ := u8_sub_ok (a := c) (b := 55#u8) (by simp; omega)
      simp only [hg1, hl1, hg2, hl2, ↓reduceIte, hr, bind_ok, h1, h2, and_self]
      exact ⟨some r, rfl, by simp [hrv]⟩
    · by_cases h3 : 97 ≤ c.val ∧ c.val ≤ 102
      · have hg1 : c ≥ 48#u8 := by scalar_tac
        have hl1 : ¬(c ≤ 57#u8) := by scalar_tac
        have hg2 : c ≥ 65#u8 := by scalar_tac
        have hl2 : ¬(c ≤ 70#u8) := by scalar_tac
        have hg3 : c ≥ 97#u8 := by scalar_tac
        have hl3 : c ≤ 102#u8 := by scalar_tac
        obtain ⟨r, hr, hrv⟩ := u8_sub_ok (a := c) (b := 87#u8) (by simp; omega)
        simp only [hg1, hl1, hg2, hl2, hg3, hl3, ↓reduceIte, hr, bind_ok, h1, h2, h3, and_self]
        exact ⟨some r, rfl, by simp [hrv]⟩
      · refine ⟨none, ?_, by simp [h1, h2, h3]⟩
        split
        · split
          · exfalso; scalar_tac
          · split
            · split
              · exfalso; scalar_tac
              · split
                · split <;> [exfalso; rfl]; scalar_tac
                · rfl
            · split
              · split <;> [exfalso; rfl]; scalar_tac
              · rfl
        · split
          · split
            · exfalso; scalar_tac
            · split
              · split <;> [exfalso; rfl]; scalar_tac
              · rfl
          · split
            · split <;> [exfalso; rfl]; scalar_tac
            · rfl

private theorem unreserved_iff_nat (b : U8) :
    Path.unreserved (toByte b) = true ↔
      (48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122) ∨
      b.val = 45 ∨ b.val = 46 ∨ b.val = 95 ∨ b.val = 126 := by
  simp only [Path.unreserved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, toByte_toNat, List.contains_cons, List.contains_nil,
    Bool.or_false, beq_iff_eq]
  have h1 : ∀ k : Nat, k < 256 → (toByte b = UInt8.ofNat k ↔ b.val = k) := by
    intro k hk
    rw [← UInt8.toNat_inj, toByte_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
  simp only [show (48 : UInt8).toNat = 48 from rfl, show (57 : UInt8).toNat = 57 from rfl,
    show (65 : UInt8).toNat = 65 from rfl, show (90 : UInt8).toNat = 90 from rfl,
    show (97 : UInt8).toNat = 97 from rfl, show (122 : UInt8).toNat = 122 from rfl,
    show (45 : UInt8) = UInt8.ofNat 45 from rfl, show (46 : UInt8) = UInt8.ofNat 46 from rfl,
    show (95 : UInt8) = UInt8.ofNat 95 from rfl, show (126 : UInt8) = UInt8.ofNat 126 from rfl,
    h1 45 (by omega), h1 46 (by omega), h1 95 (by omega), h1 126 (by omega)]
  tauto

private theorem plain_iff_nat (b : U8) :
    Path.plain (toByte b) = true ↔
      33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 35 ∧ b.val ≠ 37 ∧ b.val ≠ 63 ∧ b.val ≠ 92 := by
  simp only [Path.plain, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq, UInt8.le_iff_toNat_le, toByte_toNat, List.contains_cons,
    List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  have h1 : ∀ k : Nat, k < 256 → (toByte b = UInt8.ofNat k ↔ b.val = k) := by
    intro k hk
    rw [← UInt8.toNat_inj, toByte_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
  simp only [show (33 : UInt8).toNat = 33 from rfl, show (126 : UInt8).toNat = 126 from rfl,
    show (35 : UInt8) = UInt8.ofNat 35 from rfl, show (37 : UInt8) = UInt8.ofNat 37 from rfl,
    show (63 : UInt8) = UInt8.ofNat 63 from rfl, show (92 : UInt8) = UInt8.ofNat 92 from rfl,
    h1 35 (by omega), h1 37 (by omega), h1 63 (by omega), h1 92 (by omega)]
  omega

private theorem encoded_iff_nat (b : U8) :
    Path.encoded (toByte b) = true ↔
      32 ≤ b.val ∧ b.val ≠ 37 ∧ b.val ≠ 47 ∧ b.val ≠ 92 ∧ b.val ≠ 127 ∧
      Path.unreserved (toByte b) = false := by
  simp only [Path.encoded, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq, UInt8.le_iff_toNat_le, toByte_toNat, List.contains_cons,
    List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  have h1 : ∀ k : Nat, k < 256 → (toByte b = UInt8.ofNat k ↔ b.val = k) := by
    intro k hk
    rw [← UInt8.toNat_inj, toByte_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
  simp only [show (32 : UInt8).toNat = 32 from rfl,
    show (37 : UInt8) = UInt8.ofNat 37 from rfl, show (47 : UInt8) = UInt8.ofNat 47 from rfl,
    show (92 : UInt8) = UInt8.ofNat 92 from rfl, show (127 : UInt8) = UInt8.ofNat 127 from rfl,
    h1 37 (by omega), h1 47 (by omega), h1 92 (by omega), h1 127 (by omega)]
  cases Path.unreserved (toByte b) <;> simp

private theorem is_unreserved_spec (b : U8) :
    path.is_unreserved b = .ok (Path.unreserved (toByte b)) := by
  have hiff := unreserved_iff_nat b
  unfold path.is_unreserved
  have hok : ∀ r : Bool, (r = true ↔ Path.unreserved (toByte b) = true) →
      (Result.ok r : Result Bool) = .ok (Path.unreserved (toByte b)) := fun r hr =>
    congrArg Result.ok (Bool.eq_iff_iff.mpr hr)
  repeat (split <;> try (apply hok; rw [hiff]; constructor <;> intro _ <;> scalar_tac))

private theorem is_plain_spec (b : U8) :
    path.is_plain b = .ok (Path.plain (toByte b)) := by
  have hiff := plain_iff_nat b
  unfold path.is_plain
  have hok : ∀ r : Bool, (r = true ↔ Path.plain (toByte b) = true) →
      (Result.ok r : Result Bool) = .ok (Path.plain (toByte b)) := fun r hr =>
    congrArg Result.ok (Bool.eq_iff_iff.mpr hr)
  repeat (split <;> try (apply hok; rw [hiff]; constructor <;> intro _ <;> scalar_tac))

private theorem is_encoded_spec (b : U8) :
    path.is_encoded b = .ok (Path.encoded (toByte b)) := by
  have hiff := encoded_iff_nat b
  unfold path.is_encoded
  have hok : ∀ r : Bool, (r = true ↔ Path.encoded (toByte b) = true) →
      (Result.ok r : Result Bool) = .ok (Path.encoded (toByte b)) := fun r hr =>
    congrArg Result.ok (Bool.eq_iff_iff.mpr hr)
  split
  · split
    · split
      · split
        · split
          · rw [is_unreserved_spec b, bind_ok]
            apply hok; rw [hiff]
            cases Path.unreserved (toByte b)
            · simp; scalar_tac
            · simp
          · apply hok; rw [hiff]; constructor <;> intro _ <;> scalar_tac
        · apply hok; rw [hiff]; constructor <;> intro _ <;> scalar_tac
      · apply hok; rw [hiff]; constructor <;> intro _ <;> scalar_tac
    · apply hok; rw [hiff]; constructor <;> intro _ <;> scalar_tac
  · apply hok; rw [hiff]; constructor <;> intro _ <;> scalar_tac

private theorem unreserved_implies_plain (b : U8) (h : Path.unreserved (toByte b) = true) :
    Path.plain (toByte b) = true := by
  rw [unreserved_iff_nat] at h
  rw [plain_iff_nat]
  omega

private theorem nonascii_implies_encoded (b : U8) (h : 128 ≤ b.val) :
    Path.encoded (toByte b) = true := by
  rw [encoded_iff_nat]
  have hnu : Path.unreserved (toByte b) = false := by
    by_contra ht
    have hu := (unreserved_iff_nat b).mp (by simpa using ht)
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, hnu⟩

/-! ## 3. Double-Slash Check (`has_no_double_slash`) -/

private theorem has_no_double_slash_loop_iff (p : Slice U8) :
    ∀ d (i : Usize), p.val.length - i.val = d →
      1 ≤ i.val →
      ∀ res, path.has_no_double_slash_loop p i = .ok res →
        (res = true ↔
          ∀ k, i.val ≤ k → k < p.val.length →
            ¬(p.val[k - 1]? = some 47#u8 ∧ p.val[k]? = some 47#u8)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd hi1 res hrun
    rw [path.has_no_double_slash_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < p.val.length := by scalar_tac
      obtain ⟨im1, him1, hrun⟩ := bind_inv hrun
      have him1v : im1.val = i.val - 1 := (usize_sub_inv him1).2
      obtain ⟨bprev, hbprev, hrun⟩ := bind_inv hrun
      have hprev : p.val[i.val - 1]? = some bprev := by rw [← him1v]; exact read_inv hbprev
      split at hrun
      · rename_i hprev47
        subst hprev47
        obtain ⟨bcur, hbcur, hrun⟩ := bind_inv hrun
        have hcur : p.val[i.val]? = some bcur := read_inv hbcur
        split at hrun
        · rename_i hcur47
          subst hcur47
          simp only [Result.ok.injEq] at hrun
          subst hrun
          simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
          exact ⟨i.val, le_refl _, hilt, hprev, hcur⟩
        · rename_i hcur_ne
          obtain ⟨i5, hi5, hrun⟩ := bind_inv hrun
          have hi5v : i5.val = i.val + 1 := next_inv hi5
          have hrec := ih (p.val.length - i5.val) (by omega) i5 rfl (by omega) res hrun
          rw [hi5v] at hrec
          rw [hrec]
          constructor
          · intro hall k hge hk ⟨hp, hc⟩
            by_cases heq : k = i.val
            · subst heq
              rw [hcur] at hc
              exact hcur_ne (Option.some.inj hc)
            · exact hall k (by omega) hk ⟨hp, hc⟩
          · intro hall k hge hk
            exact hall k (by omega) hk
      · rename_i hprev_ne
        obtain ⟨i4, hi4, hrun⟩ := bind_inv hrun
        have hi4v : i4.val = i.val + 1 := next_inv hi4
        have hrec := ih (p.val.length - i4.val) (by omega) i4 rfl (by omega) res hrun
        rw [hi4v] at hrec
        rw [hrec]
        constructor
        · intro hall k hge hk ⟨hp, hc⟩
          by_cases heq : k = i.val
          · subst heq
            rw [hprev] at hp
            exact hprev_ne (Option.some.inj hp)
          · exact hall k (by omega) hk ⟨hp, hc⟩
        · intro hall k hge hk
          exact hall k (by omega) hk
    · rename_i hge
      simp only [Result.ok.injEq] at hrun
      subst hrun
      simp only [true_iff]
      intro k hk hlt
      have : p.val.length ≤ i.val := by scalar_tac
      omega

private theorem zip_tail_contains_iff (xs : List UInt8) (a b : UInt8) :
    (xs.zip xs.tail).contains (a, b) = true ↔
      ∃ k, 1 ≤ k ∧ k < xs.length ∧ xs[k - 1]? = some a ∧ xs[k]? = some b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hih : ((y :: ys).zip ys).contains (a, b) = true ↔
          ∃ k, 1 ≤ k ∧ k < (y :: ys).length ∧ (y :: ys)[k - 1]? = some a ∧ (y :: ys)[k]? = some b := by
        simpa only [List.tail_cons] using ih
      simp only [List.tail_cons, List.zip_cons_cons, List.contains_cons, Bool.or_eq_true,
        beq_iff_eq, Prod.mk.injEq]
      rw [hih]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨k, hk1, hkl, hp, hc⟩)
        · exact ⟨1, le_refl _, by simp, by simp [h1], by simp [h2]⟩
        · refine ⟨k + 1, by omega, by simp at hkl ⊢; omega, ?_, ?_⟩
          · cases k with
            | zero => omega
            | succ k' => simpa using hp
          · simpa using hc
      · rintro ⟨k, hk1, hkl, hp, hc⟩
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            simp at hp hc
            exact .inl ⟨hp.symm, hc.symm⟩
          | succ k'' =>
            refine .inr ⟨k'' + 1, by omega, by simp at hkl ⊢; omega, ?_, ?_⟩
            · simpa using hp
            · simpa using hc

private theorem has_no_double_slash_iff (p : Slice U8) (res : Bool)
    (h : path.has_no_double_slash p = .ok res) :
    res = !((toBytes p.val).zip (toBytes p.val).tail).contains (47, 47) := by
  have hloop := has_no_double_slash_loop_iff p (p.val.length - 1) 1#usize (by rfl) (by decide) res h
  apply Bool.eq_iff_iff.mpr
  rw [hloop, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, zip_tail_contains_iff]
  simp only [show (1#usize).val = 1 from rfl, not_exists, not_and]
  constructor
  · intro hall k hk1 hkl hp hc
    have hkl' : k < p.val.length := by simpa [toBytes] using hkl
    have hpm : p.val[k - 1]? = some 47#u8 := by
      simp only [toBytes, List.getElem?_map] at hp
      cases hget : p.val[k - 1]? with
      | none => simp [hget] at hp
      | some v =>
        simp only [hget, Option.map_some, Option.some.injEq] at hp
        have : v = 47#u8 := toByte_eq_iff.mp hp
        rw [this]
    have hcm : p.val[k]? = some 47#u8 := by
      simp only [toBytes, List.getElem?_map] at hc
      cases hget : p.val[k]? with
      | none => simp [hget] at hc
      | some v =>
        simp only [hget, Option.map_some, Option.some.injEq] at hc
        have : v = 47#u8 := toByte_eq_iff.mp hc
        rw [this]
    exact hall k hk1 hkl' hpm hcm
  · intro hall k hk1 hkl hp hc
    exact hall k hk1 (by simpa [toBytes] using hkl)
      (by simp [toBytes, hp]; rfl) (by simp [toBytes, hc]; rfl)

/-! ## 4. Dot-Segment Check (`has_no_dot_segments`) -/

private def segSafe (part : List UInt8) : Bool :=
  part != [46] && part != [46, 46]

private def dotState : List UInt8 → U8
  | [] => 0#u8
  | [46] => 1#u8
  | [46, 46] => 2#u8
  | _ => 3#u8

private theorem segSafe_iff_dotState (cur : List UInt8) :
    segSafe cur = true ↔ dotState cur ≠ 1#u8 ∧ dotState cur ≠ 2#u8 := by
  match cur with
  | [] => decide
  | [46] => decide
  | [46, 46] => decide
  | [a] =>
    by_cases h : a = 46
    · subst h; decide
    · simp [segSafe, dotState, h]
  | [a, b] =>
    by_cases h1 : a = 46 <;> by_cases h2 : b = 46
    · subst h1 h2; decide
    · simp [segSafe, dotState, h1, h2]
    · simp [segSafe, dotState, h1, h2]
    · simp [segSafe, dotState, h1, h2]
  | a :: b :: c :: rest =>
    simp [segSafe, dotState]

private theorem dotState_append_dot (cur : List UInt8) :
    dotState (cur ++ [46]) =
      if dotState cur = 0#u8 then 1#u8
      else if dotState cur = 1#u8 then 2#u8
      else 3#u8 := by
  match cur with
  | [] => rfl
  | [46] => rfl
  | [46, 46] => rfl
  | [a] =>
    by_cases h : a = 46
    · subst h; rfl
    · simp [dotState, h]
  | [a, b] =>
    by_cases h1 : a = 46 <;> by_cases h2 : b = 46
    · subst h1 h2; rfl
    · simp [dotState, h1, h2]
    · simp [dotState, h1, h2]
    · simp [dotState, h1, h2]
  | a :: b :: c :: rest =>
    simp [dotState]

private theorem dotState_append_other (cur : List UInt8) (b : UInt8) (hb : b ≠ 46) :
    dotState (cur ++ [b]) = 3#u8 := by
  match cur with
  | [] => simp [dotState, hb]
  | [a] => simp [dotState, hb]
  | a :: b' :: rest => simp [dotState]

private theorem splitOn_cons_eq (x : UInt8) (xs : List UInt8) :
    (x :: xs).splitOn 47 =
      if x == 47 then [] :: xs.splitOn 47
      else List.modifyHead (List.cons x) (xs.splitOn 47) :=
  List.splitOnP_cons_eq_ite_modifyHead x xs

private theorem splitOn_append_no_sep (cur : List UInt8) (hcur : ∀ c ∈ cur, c ≠ 47)
    (rest : List UInt8) :
    match rest.splitOn 47 with
    | [] => False
    | hd :: tl => (cur ++ rest).splitOn 47 = (cur ++ hd) :: tl := by
  induction cur with
  | nil =>
    cases h : rest.splitOn 47 with
    | nil => exact absurd h (List.splitOn_ne_nil 47 rest)
    | cons hd tl => simp [h]
  | cons x xs ih =>
    have hx : x ≠ 47 := hcur x List.mem_cons_self
    have hxs : ∀ c ∈ xs, c ≠ 47 := fun c hc => hcur c (List.mem_cons_of_mem _ hc)
    have hrec := ih hxs
    cases h : rest.splitOn 47 with
    | nil => rw [h] at hrec; exact hrec
    | cons hd tl =>
      rw [h] at hrec
      simp only [List.cons_append, splitOn_cons_eq, beq_eq_false_iff_ne.mpr hx,
        Bool.false_eq_true, ↓reduceIte, hrec, List.modifyHead]

private theorem splitOn_cons_slash (cur : List UInt8) (hcur : ∀ c ∈ cur, c ≠ 47)
    (tail : List UInt8) :
    (cur ++ 47 :: tail).splitOn 47 = cur :: tail.splitOn 47 := by
  have h := splitOn_append_no_sep cur hcur (47 :: tail)
  simp only [splitOn_cons_eq, beq_self_eq_true, ↓reduceIte] at h
  simpa using h

private theorem has_no_dot_segments_loop_iff (p : Slice U8) :
    ∀ d (i : Usize) (cur : List UInt8),
      p.val.length - i.val = d →
      (∀ c ∈ cur, c ≠ 47) →
      ∀ res, path.has_no_dot_segments_loop p (dotState cur) i = .ok res →
        res = ((cur ++ toBytes (p.val.drop i.val)).splitOn 47).all segSafe := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i cur hd hcur res hrun
    rw [path.has_no_dot_segments_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < p.val.length := by scalar_tac
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      have hdrop : p.val.drop i.val = b :: p.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hilt]
        have heq : p.val[i.val] = b :=
          Option.some.inj (by rw [← read_inv hb, List.getElem?_eq_getElem hilt])
        rw [heq]
      rw [hdrop]
      simp only [toBytes, List.map_cons]
      split at hrun
      · rename_i hb47
        subst hb47
        have htb : toByte 47#u8 = 47 := rfl
        rw [htb, splitOn_cons_slash cur hcur]
        simp only [List.all_cons]
        split at hrun
        · rename_i hs1
          simp only [Result.ok.injEq] at hrun; subst hrun
          have hunsafe : segSafe cur = false := by
            by_contra htrue
            have hsafe := (segSafe_iff_dotState cur).mp (by simpa using htrue)
            exact hsafe.1 hs1
          simp [hunsafe]
        · rename_i hns1
          split at hrun
          · rename_i hs2
            simp only [Result.ok.injEq] at hrun; subst hrun
            have hunsafe : segSafe cur = false := by
              by_contra htrue
              have hsafe := (segSafe_iff_dotState cur).mp (by simpa using htrue)
              exact hsafe.2 hs2
            simp [hunsafe]
          · rename_i hns2
            obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
            have hi2v : i2.val = i.val + 1 := next_inv hi2
            have hsafe : segSafe cur = true := (segSafe_iff_dotState cur).mpr ⟨hns1, hns2⟩
            have hrec := ih (p.val.length - i2.val) (by omega) i2 [] rfl (by simp) res hrun
            rw [hi2v] at hrec
            simpa [hsafe, toBytes] using hrec
      · rename_i hb_ne
        have htb_ne : toByte b ≠ 47 := fun h => hb_ne (toByte_eq_iff.mp h)
        have hcur' : ∀ c ∈ cur ++ [toByte b], c ≠ 47 := by
          intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hcur c h1
          · simp at h2; subst h2; exact htb_ne
        obtain ⟨st1, hst1, hrun⟩ := bind_inv hrun
        obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
        have hi2v : i2.val = i.val + 1 := next_inv hi2
        have hst1_eq : st1 = dotState (cur ++ [toByte b]) := by
          split at hst1
          · rename_i hb46
            subst hb46
            have htb : toByte 46#u8 = 46 := rfl
            rw [htb, dotState_append_dot]
            split at hst1
            · rename_i h0; simp only [Result.ok.injEq] at hst1; simp [h0, hst1]
            · rename_i hn0
              split at hst1
              · rename_i h1; simp only [Result.ok.injEq] at hst1; simp [h1, hst1]
              · rename_i hn1; simp only [Result.ok.injEq] at hst1; simp [hn0, hn1, hst1]
          · rename_i hb_ne46
            have htb_ne46 : toByte b ≠ 46 := fun h => hb_ne46 (toByte_eq_iff.mp h)
            simp only [Result.ok.injEq] at hst1
            rw [dotState_append_other cur (toByte b) htb_ne46, ← hst1]
        rw [hst1_eq] at hrun
        have hrec := ih (p.val.length - i2.val) (by omega) i2 (cur ++ [toByte b]) rfl hcur' res hrun
        rw [hi2v] at hrec
        simpa [toBytes, List.append_assoc] using hrec
    · rename_i hge
      have hnil : p.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      rw [hnil]
      simp only [toBytes, List.map_nil, List.append_nil]
      have hsp : cur.splitOn 47 = [cur] := by
        have h := splitOn_append_no_sep cur hcur []
        simp only [List.splitOn_nil, List.append_nil] at h
        exact h
      rw [hsp, List.all_cons, List.all_nil, Bool.and_true]
      split at hrun
      · rename_i hne1
        simp only [Result.ok.injEq] at hrun
        subst hrun
        have h1 : dotState cur ≠ 1#u8 := by simpa [bne_iff_ne] using hne1
        apply Bool.eq_iff_iff.mpr
        rw [segSafe_iff_dotState]
        simp [bne_iff_ne, h1]
      · rename_i heq1
        simp only [Result.ok.injEq] at hrun
        subst hrun
        have h1 : dotState cur = 1#u8 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using heq1)
        symm
        by_contra htrue
        have hsafe := (segSafe_iff_dotState cur).mp (by simpa using htrue)
        exact hsafe.1 h1

private theorem valid_shape_eq (p : Slice U8) (res : Bool)
    (h : path.valid_shape p = .ok res) :
    res = Path.shape (toBytes p.val) := by
  unfold path.valid_shape at h
  obtain ⟨empty, hempty, h⟩ := bind_inv h
  have hempty_iff := slice_is_empty_inv hempty
  cases empty with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq] at h
    subst h
    have hnil : p.val = [] := List.eq_nil_of_length_eq_zero (hempty_iff.mp rfl)
    simp [Path.shape, toBytes, hnil]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hne : p.val.length ≠ 0 := fun h0 => by cases (hempty_iff.mpr h0)
    obtain ⟨b0, hb0, h⟩ := bind_inv h
    have hhead : (toBytes p.val).head? = some (toByte b0) := by
      cases hp : p.val with
      | nil => simp [hp] at hne
      | cons x xs =>
        have hx := read_inv hb0
        simp [hp] at hx
        subst hx
        rfl
    split at h
    · rename_i hb0_ne
      simp only [Result.ok.injEq] at h
      subst h
      have hne47 : toByte b0 ≠ 47 := fun heq => by
        have : b0 = 47#u8 := toByte_eq_iff.mp heq
        simp [this] at hb0_ne
      simp [Path.shape, hhead, hne47]
    · rename_i hb0_eq
      have hb047 : b0 = 47#u8 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hb0_eq)
      subst hb047
      obtain ⟨nodup, hnodup, h⟩ := bind_inv h
      have hnodup_eq := has_no_double_slash_iff p nodup hnodup
      cases nodup with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
        subst h
        unfold Path.shape
        rw [hhead, show toByte 47#u8 = 47 from rfl, ← hnodup_eq]
        rfl
      | true =>
        simp only [↓reduceIte] at h
        have hdots := has_no_dot_segments_loop_iff p (p.val.length - 1) 1#usize [] rfl (by simp) res h
        have hdrop1 : (toBytes p.val).drop 1 = toBytes (p.val.drop 1) := by
          simp [toBytes]
        rw [hdots]
        simp only [Path.shape, hhead, show toByte 47#u8 = 47 from rfl, beq_self_eq_true,
          ← hnodup_eq, Bool.true_and, hdrop1, List.nil_append, show (1#usize).val = 1 from rfl]
        rfl

/-! ## 5. Single-Pass Scanner & Printer (`scan_and_print` & `canon_bytes`) -/

private def specScanned (xs : Path.Bytes) : Option Path.Bytes :=
  match Path.scan xs with
  | none => none
  | some ts => if ts.all Path.Token.valid then some (ts.flatMap Path.Token.print) else none

private theorem scan_cons_pct (a b : UInt8) (rest : Path.Bytes) :
    Path.scan (37 :: a :: b :: rest) =
      match Path.decode a b with
      | none => none
      | some v =>
        match Path.scan rest with
        | none => none
        | some ts => some ((if Path.unreserved v then Path.Token.raw v else Path.Token.pct v) :: ts) := by
  rw [Path.scan]
  simp only [↓reduceIte, Option.bind_eq_bind]
  cases Path.decode a b with
  | none => rfl
  | some v =>
    cases Path.scan rest with
    | none => rfl
    | some ts => rfl

private theorem scan_cons_other (c : UInt8) (hc : c ≠ 37) (rest : Path.Bytes) :
    Path.scan (c :: rest) =
      match Path.scan rest with
      | none => none
      | some ts => some ((if c < 128 then Path.Token.raw c else Path.Token.pct c) :: ts) := by
  rw [Path.scan.eq_def]
  simp only [hc, ↓reduceIte, Option.bind_eq_bind]
  cases Path.scan rest with
  | none => rfl
  | some ts => rfl

private theorem scan_and_print_loop_eq (input : Slice U8) :
    ∀ d (acc : alloc.vec.Vec U8) (i : Usize),
      input.val.length - i.val = d →
      ∀ res, path.scan_and_print_loop input acc i = .ok res →
        res.map (fun v => toBytes v.val) =
          (specScanned (toBytes (input.val.drop i.val))).map (fun tail => toBytes acc.val ++ tail) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro acc i hd res hrun
    rw [path.scan_and_print_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < input.val.length := by scalar_tac
      obtain ⟨c, hc, hrun⟩ := bind_inv hrun
      have hdrop1 : input.val.drop i.val = c :: input.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hilt]
        have heq : input.val[i.val] = c :=
          Option.some.inj (by rw [← read_inv hc, List.getElem?_eq_getElem hilt])
        rw [heq]
      rw [hdrop1]
      split at hrun
      · rename_i hc37
        subst hc37
        obtain ⟨rem, hrem, hrun⟩ := bind_inv hrun
        have hremv : rem.val = input.val.length - i.val := (usize_sub_inv hrem).2
        split at hrun
        · rename_i hshort
          simp only [Result.ok.injEq] at hrun; subst hrun
          have hlen_lt : (input.val.drop (i.val + 1)).length < 2 := by
            rw [List.length_drop]; scalar_tac
          cases hd1 : input.val.drop (i.val + 1) with
          | nil => simp [specScanned, toBytes, Path.scan, show toByte 37#u8 = 37 from rfl]
          | cons a rest1 =>
            cases rest1 with
            | nil => simp [specScanned, toBytes, Path.scan, show toByte 37#u8 = 37 from rfl]
            | cons b rest2 => simp [hd1] at hlen_lt
        · rename_i hlong
          have h3 : i.val + 2 < input.val.length := by scalar_tac
          obtain ⟨i4, hi4, hrun⟩ := bind_inv hrun
          have hi4v : i4.val = i.val + 1 := next_inv hi4
          obtain ⟨a, ha, hrun⟩ := bind_inv hrun
          obtain ⟨oa, hoa, hrun⟩ := bind_inv hrun
          obtain ⟨oa', hoa', hoa_spec⟩ := hex_digit_spec a
          have hoa_eq : oa = oa' := (Result.ok.injEq ..).mp (hoa.symm.trans hoa')
          subst hoa_eq
          have hdrop3 : input.val.drop (i.val + 1) = a :: input.val.drop (i.val + 2) := by
            rw [List.drop_eq_getElem_cons (by omega)]
            have ha_get : input.val[i.val + 1]? = some a := by rw [← hi4v]; exact read_inv ha
            have heq : input.val[i.val + 1]'(by omega) = a :=
              Option.some.inj (by rw [← ha_get, List.getElem?_eq_getElem (by omega)])
            rw [heq]
          rw [hdrop3]
          cases oa with
          | none =>
            simp only [Result.ok.injEq] at hrun; subst hrun
            have hda : Path.digit (toByte a) = none := by simpa using hoa_spec.symm
            cases hd2 : input.val.drop (i.val + 2) with
            | nil => simp [specScanned, toBytes, Path.scan, show toByte 37#u8 = 37 from rfl]
            | cons b rest2 =>
              simp [specScanned, toBytes, Path.scan, Path.decode, hda,
                show toByte 37#u8 = 37 from rfl]
          | some dhi =>
            dsimp only at hrun
            obtain ⟨i6, hi6, hrun⟩ := bind_inv hrun
            have hi6v : i6.val = i.val + 2 := add_inv hi6
            obtain ⟨b, hb, hrun⟩ := bind_inv hrun
            obtain ⟨ob, hob, hrun⟩ := bind_inv hrun
            obtain ⟨ob', hob', hob_spec⟩ := hex_digit_spec b
            have hob_eq : ob = ob' := (Result.ok.injEq ..).mp (hob.symm.trans hob')
            subst hob_eq
            have hdrop4 : input.val.drop (i.val + 2) = b :: input.val.drop (i.val + 3) := by
              rw [List.drop_eq_getElem_cons h3]
              have hb_get : input.val[i.val + 2]? = some b := by rw [← hi6v]; exact read_inv hb
              have heq : input.val[i.val + 2]'h3 = b :=
                Option.some.inj (by rw [← hb_get, List.getElem?_eq_getElem h3])
              rw [heq]
            rw [hdrop4]
            have hda : Path.digit (toByte a) = some dhi.val := by simpa using hoa_spec.symm
            cases ob with
            | none =>
              simp only [Result.ok.injEq] at hrun; subst hrun
              have hdb : Path.digit (toByte b) = none := by simpa using hob_spec.symm
              simp [specScanned, toBytes, Path.scan, Path.decode, hda, hdb,
                show toByte 37#u8 = 37 from rfl]
            | some dlo =>
              dsimp only at hrun
              have hdb : Path.digit (toByte b) = some dlo.val := by simpa using hob_spec.symm
              obtain ⟨hi16, hhi16, hrun⟩ := bind_inv hrun
              obtain ⟨v, hv, hrun⟩ := bind_inv hrun
              have hvv : v.val = 16 * dhi.val + dlo.val := by
                have hm := u8_mul_inv hhi16
                have ha' := u8_add_inv hv
                have h16 : (16#u8).val = 16 := rfl
                rw [h16] at hm
                omega
              have hdec : Path.decode (toByte a) (toByte b) = some (toByte v) := by
                unfold Path.decode
                rw [hda, hdb]
                change some (UInt8.ofNat (16 * dhi.val + dlo.val)) = some (toByte v)
                rw [← hvv]; rfl
              obtain ⟨bunres, hbunres, hrun⟩ := bind_inv hrun
              have hbunres_eq : bunres = Path.unreserved (toByte v) :=
                (Result.ok.injEq ..).mp (hbunres.symm.trans (is_unreserved_spec v))
              subst hbunres_eq
              cases hun : Path.unreserved (toByte v) with
              | true =>
                rw [hun] at hrun
                simp only [↓reduceIte] at hrun
                obtain ⟨out1, hout1, hrun⟩ := bind_inv hrun
                obtain ⟨i9, hi9, hrun⟩ := bind_inv hrun
                have hi9v : i9.val = i.val + 3 := add_inv hi9
                have hout1v : out1.val = acc.val ++ [v] := vec_push_inv hout1
                have hrec := ih (input.val.length - i9.val) (by omega) out1 i9 rfl res hrun
                rw [hi9v, hout1v] at hrec
                rw [hrec]
                have hpl : Path.plain (toByte v) = true := unreserved_implies_plain v hun
                unfold specScanned
                simp only [toBytes, List.map_cons, show toByte 37#u8 = 37 from rfl]
                rw [scan_cons_pct, hdec]
                simp only [hun, ↓reduceIte]
                cases Path.scan (List.map toByte (input.val.drop (i.val + 3))) with
                | none => rfl
                | some ts =>
                  simp only [List.all_cons, Path.Token.valid, hpl, Bool.true_and,
                    List.flatMap_cons, Path.Token.print]
                  split <;> simp [List.map_append, List.append_assoc]
              | false =>
                rw [hun] at hrun
                simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                obtain ⟨benc, hbenc, hrun⟩ := bind_inv hrun
                have hbenc_eq : benc = Path.encoded (toByte v) :=
                  (Result.ok.injEq ..).mp (hbenc.symm.trans (is_encoded_spec v))
                subst hbenc_eq
                cases henc : Path.encoded (toByte v) with
                | false =>
                  rw [henc] at hrun
                  simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hrun
                  subst hrun
                  unfold specScanned
                  simp only [Option.map_none, toBytes, List.map_cons,
                    show toByte 37#u8 = 37 from rfl]
                  rw [scan_cons_pct, hdec]
                  simp only [hun, Bool.false_eq_true, ↓reduceIte]
                  cases Path.scan (List.map toByte (input.val.drop (i.val + 3))) with
                  | none => rfl
                  | some ts => simp [Path.Token.valid, henc]
                | true =>
                  rw [henc] at hrun
                  simp only [↓reduceIte] at hrun
                  obtain ⟨out1, hout1, hrun⟩ := bind_inv hrun
                  obtain ⟨q, hq, hrun⟩ := bind_inv hrun
                  obtain ⟨qh, hqh, hrun⟩ := bind_inv hrun
                  obtain ⟨out2, hout2, hrun⟩ := bind_inv hrun
                  obtain ⟨r, hr, hrun⟩ := bind_inv hrun
                  obtain ⟨rh, hrh, hrun⟩ := bind_inv hrun
                  obtain ⟨out3, hout3, hrun⟩ := bind_inv hrun
                  obtain ⟨i13, hi13, hrun⟩ := bind_inv hrun
                  have hi13v : i13.val = i.val + 3 := add_inv hi13
                  have hqv : q.val = v.val / 16 := (u8_div_inv hq).2
                  have hrv : r.val = v.val % 16 := (u8_rem_inv hr).2
                  have hvlt : v.val < 256 := v.bv.isLt
                  obtain ⟨qh', hqh', hqh_spec⟩ := hex_upper_spec q (by omega)
                  have hqh_eq : qh = qh' := (Result.ok.injEq ..).mp (hqh.symm.trans hqh')
                  subst hqh_eq
                  obtain ⟨rh', hrh', hrh_spec⟩ := hex_upper_spec r (by omega)
                  have hrh_eq : rh = rh' := (Result.ok.injEq ..).mp (hrh.symm.trans hrh')
                  subst hrh_eq
                  have hout3v : out3.val = acc.val ++ [37#u8, qh, rh] := by
                    rw [vec_push_inv hout3, vec_push_inv hout2, vec_push_inv hout1]
                    simp [List.append_assoc]
                  have hesc : toBytes [37#u8, qh, rh] = Path.escape (toByte v) := by
                    simp [toBytes, Path.escape, hqh_spec, hrh_spec, hqv, hrv, toByte_toNat,
                      show toByte 37#u8 = 37 from rfl]
                  have hrec := ih (input.val.length - i13.val) (by omega) out3 i13 rfl res hrun
                  rw [hi13v, hout3v] at hrec
                  rw [hrec]
                  unfold specScanned
                  simp only [toBytes, List.map_cons, show toByte 37#u8 = 37 from rfl]
                  rw [scan_cons_pct, hdec]
                  simp only [hun, Bool.false_eq_true, ↓reduceIte]
                  cases Path.scan (List.map toByte (input.val.drop (i.val + 3))) with
                  | none => rfl
                  | some ts =>
                    simp only [List.all_cons, Path.Token.valid, henc, Bool.true_and,
                      List.flatMap_cons, Path.Token.print]
                    split
                    · simp only [Option.map_some, Option.some.injEq, List.map_append]
                      rw [List.append_assoc]
                      congr 1
                      simpa [toBytes] using congrArg (· ++ ts.flatMap Path.Token.print) hesc
                    · rfl
      · rename_i hc_ne37
        have htc_ne37 : toByte c ≠ 37 := fun h => hc_ne37 (toByte_eq_iff.mp h)
        split at hrun
        · rename_i hlt128
          have hclt : c.val < 128 := by scalar_tac
          have htc_lt : toByte c < 128 := by
            rw [UInt8.lt_iff_toNat_lt, toByte_toNat]; exact hclt
          obtain ⟨bpl, hbpl, hrun⟩ := bind_inv hrun
          have hbpl_eq : bpl = Path.plain (toByte c) :=
            (Result.ok.injEq ..).mp (hbpl.symm.trans (is_plain_spec c))
          subst hbpl_eq
          cases hpl : Path.plain (toByte c) with
          | false =>
            rw [hpl] at hrun
            simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hrun
            subst hrun
            unfold specScanned
            simp only [Option.map_none, toBytes, List.map_cons]
            rw [scan_cons_other (toByte c) htc_ne37]
            simp only [htc_lt, ↓reduceIte]
            cases Path.scan (List.map toByte (input.val.drop (i.val + 1))) with
            | none => rfl
            | some ts => simp [Path.Token.valid, hpl]
          | true =>
            rw [hpl] at hrun
            simp only [↓reduceIte] at hrun
            obtain ⟨out1, hout1, hrun⟩ := bind_inv hrun
            obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
            have hi2v : i2.val = i.val + 1 := next_inv hi2
            have hout1v : out1.val = acc.val ++ [c] := vec_push_inv hout1
            have hrec := ih (input.val.length - i2.val) (by omega) out1 i2 rfl res hrun
            rw [hi2v, hout1v] at hrec
            rw [hrec]
            unfold specScanned
            simp only [toBytes, List.map_cons]
            rw [scan_cons_other (toByte c) htc_ne37]
            simp only [htc_lt, ↓reduceIte]
            cases Path.scan (List.map toByte (input.val.drop (i.val + 1))) with
            | none => rfl
            | some ts =>
              simp only [List.all_cons, Path.Token.valid, hpl, Bool.true_and,
                List.flatMap_cons, Path.Token.print]
              split <;> simp [List.map_append, List.append_assoc]
        · rename_i hge128
          have hcge : 128 ≤ c.val := by scalar_tac
          have htc_nlt : ¬(toByte c < 128) := by
            rw [UInt8.lt_iff_toNat_lt, toByte_toNat]; change ¬(c.val < 128); omega
          have henc : Path.encoded (toByte c) = true := nonascii_implies_encoded c hcge
          obtain ⟨out1, hout1, hrun⟩ := bind_inv hrun
          obtain ⟨q, hq, hrun⟩ := bind_inv hrun
          obtain ⟨qh, hqh, hrun⟩ := bind_inv hrun
          obtain ⟨out2, hout2, hrun⟩ := bind_inv hrun
          obtain ⟨r, hr, hrun⟩ := bind_inv hrun
          obtain ⟨rh, hrh, hrun⟩ := bind_inv hrun
          obtain ⟨out3, hout3, hrun⟩ := bind_inv hrun
          obtain ⟨i6, hi6, hrun⟩ := bind_inv hrun
          have hi6v : i6.val = i.val + 1 := next_inv hi6
          have hqv : q.val = c.val / 16 := (u8_div_inv hq).2
          have hrv : r.val = c.val % 16 := (u8_rem_inv hr).2
          have hclt : c.val < 256 := c.bv.isLt
          obtain ⟨qh', hqh', hqh_spec⟩ := hex_upper_spec q (by omega)
          have hqh_eq : qh = qh' := (Result.ok.injEq ..).mp (hqh.symm.trans hqh')
          subst hqh_eq
          obtain ⟨rh', hrh', hrh_spec⟩ := hex_upper_spec r (by omega)
          have hrh_eq : rh = rh' := (Result.ok.injEq ..).mp (hrh.symm.trans hrh')
          subst hrh_eq
          have hout3v : out3.val = acc.val ++ [37#u8, qh, rh] := by
            rw [vec_push_inv hout3, vec_push_inv hout2, vec_push_inv hout1]
            simp [List.append_assoc]
          have hesc : toBytes [37#u8, qh, rh] = Path.escape (toByte c) := by
            simp [toBytes, Path.escape, hqh_spec, hrh_spec, hqv, hrv, toByte_toNat,
              show toByte 37#u8 = 37 from rfl]
          have hrec := ih (input.val.length - i6.val) (by omega) out3 i6 rfl res hrun
          rw [hi6v, hout3v] at hrec
          rw [hrec]
          unfold specScanned
          simp only [toBytes, List.map_cons]
          rw [scan_cons_other (toByte c) htc_ne37]
          simp only [htc_nlt, ↓reduceIte]
          cases Path.scan (List.map toByte (input.val.drop (i.val + 1))) with
          | none => rfl
          | some ts =>
            simp only [List.all_cons, Path.Token.valid, henc, Bool.true_and,
              List.flatMap_cons, Path.Token.print]
            split
            · simp only [Option.map_some, Option.some.injEq, List.map_append]
              rw [List.append_assoc]
              congr 1
              simpa [toBytes] using congrArg (· ++ ts.flatMap Path.Token.print) hesc
            · rfl
    · rename_i hge
      simp only [Result.ok.injEq] at hrun
      subst hrun
      have hnil : input.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      simp [hnil, specScanned, toBytes, Path.scan]

/-- Exact soundness and completeness of `src/routing/path.rs::canon_bytes`
    against Tier-0 `Spec.Path.canon`. -/
theorem canon_bytes_eq (input : Slice U8) (res : Option (alloc.vec.Vec U8))
    (h : path.canon_bytes input = .ok res) :
    res.map (fun v => toBytes v.val) = Path.canon (toBytes input.val) := by
  unfold path.canon_bytes at h
  obtain ⟨o, ho, h⟩ := bind_inv h
  have hscan := scan_and_print_loop_eq input input.val.length (alloc.vec.Vec.new U8) 0#usize
    (by simp) o ho
  have hscan' : o.map (fun v => toBytes v.val) = specScanned (toBytes input.val) := by
    have hmap : ∀ x : Option Path.Bytes, x.map (fun tail => toBytes (alloc.vec.Vec.new U8).val ++ tail) = x := by
      intro x; cases x <;> simp [toBytes, show (alloc.vec.Vec.new U8).val = [] from rfl]
    rw [hmap, show (0#usize).val = 0 from rfl, List.drop_zero] at hscan
    exact hscan
  cases o with
  | none =>
    simp only [Result.ok.injEq] at h; subst h
    simp only [Option.map_none] at hscan' ⊢
    unfold Path.canon
    unfold specScanned at hscan'
    cases hs : Path.scan (toBytes input.val) with
    | none => rfl
    | some ts =>
      rw [hs] at hscan'
      dsimp only at hscan'
      split at hscan'
      · cases hscan'
      · rename_i hinv
        have hfalse : ts.all Path.Token.valid = false := by
          cases hts : ts.all Path.Token.valid with
          | true => exact absurd hts hinv
          | false => rfl
        simp only [Option.bind_eq_bind, Option.bind_some, hfalse, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
  | some v =>
    dsimp only at h
    obtain ⟨ok, hok, h⟩ := bind_inv h
    have hshape := valid_shape_eq (alloc.vec.Vec.deref v) ok hok
    have hderef : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    rw [hderef] at hshape
    simp only [Option.map_some] at hscan'
    unfold Path.canon
    unfold specScanned at hscan'
    cases hs : Path.scan (toBytes input.val) with
    | none => rw [hs] at hscan'; cases hscan'
    | some ts =>
      rw [hs] at hscan'
      dsimp only at hscan'
      split at hscan'
      · rename_i hval
        have hv_eq : toBytes v.val = ts.flatMap Path.Token.print := Option.some.inj hscan'
        simp only [Option.bind_eq_bind, Option.bind_some, hval, Bool.true_and, ← hv_eq, ← hshape]
        cases ok with
        | true =>
          simp only [↓reduceIte, Result.ok.injEq] at h
          subst h
          rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
          subst h
          rfl
      · cases hscan'

/-- Every successful `path::canon_bytes` output is canonical, well-shaped, and
    printable graphic ASCII (`33 ≤ b ≤ 126`, hence automatically valid UTF-8). -/
theorem canon_bytes_canonical (input : Slice U8) (out : alloc.vec.Vec U8)
    (h : path.canon_bytes input = .ok (some out)) :
    Path.Canonical (toBytes out.val) ∧
    Path.shape (toBytes out.val) = true ∧
    (toBytes out.val).all Path.graphic = true := by
  have heq := canon_bytes_eq input (some out) h
  exact Path.canonical_of_success heq.symm

#print axioms canon_bytes_eq
#print axioms canon_bytes_canonical

end GateStudy.PathProof
