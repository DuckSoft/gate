import Spec.Transform
import Proof.Transform
import Loops
import Shared.PathProof
import Transform

/-!
# Extracted Upstream Request Transformation Kernel Proofs (Issue #42)

Proves exact equivalence between the Aeneas-extracted zero-dependency Rust
kernels in `src/proxy/transform.rs` and Tier-0 `GateStudy.Spec.Transform`:

- `classify_header_eq` — case-insensitive header ownership classification
- `valid_header_value_eq` — header value byte & no-OWS validation
- `valid_header_prefix_eq` — header credential prefix validation (no leading OWS)
- `validate_credential_len_eq` — trailing newline trim, 4 KiB budget, destination checks
- `percent_encode_component_eq` — RFC 3986 component percent-encoding
- `retain_query_eq` — Mode-3 ordered-field retention & `%XX`/empty-name rejection
- `checked_target_len_iff` — overflow-free bounded target length check
- `assemble_target_eq` — bounded final URI target assembly (`414` on overflow)
-/

open Aeneas Aeneas.Std Result GateStudy.Loops GateStudy.Spec GateStudy.Spec.Path
open GateStudy.Spec.Transform GateStudy.PathProof

namespace GateStudy.TransformProof

/-! ## 1. Type Bridges & Scalar / Slice / Vec Helpers -/

def toHeaderClass : transform.HeaderClass → Spec.Transform.HeaderClass
  | .Application => .application
  | .AuthOnly => .authOnly
  | .RemoveOnly => .removeOnly
  | .Reserved => .reserved

def toSelection (mode : transform.SelectionMode) (names : List Path.Bytes) : Selection :=
  match mode with
  | .All => .all
  | .Only => .only names
  | .Except => .except names

/-- Byte slice `[start, stop)` viewed as `Spec.Path.Bytes`. -/
def subBytes (s : Slice U8) (start stop : Nat) : Path.Bytes :=
  toBytes ((s.val.drop start).take (stop - start))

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

private theorem toByte_eq_val_iff (b : U8) (k : UInt8) :
    toByte b = k ↔ b.val = k.toNat := by
  rw [← UInt8.toNat_inj, toByte_toNat]

private theorem toBytes_append (xs ys : List U8) :
    toBytes (xs ++ ys) = toBytes xs ++ toBytes ys := List.map_append ..

private theorem toBytes_length (xs : List U8) : (toBytes xs).length = xs.length :=
  List.length_map ..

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

private theorem u8_add_inv {x y z : U8} (h : (x + y : Result U8) = .ok z) :
    z.val = x.val + y.val := by
  change UScalar.add x y = .ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst z; rfl

private theorem u8_sub_inv {x y z : U8} (h : (x - y : Result U8) = .ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  change UScalar.sub x y = .ok z at h
  unfold UScalar.sub at h
  split at h
  · simp at h
  · simp at h
    subst z
    refine ⟨by scalar_tac, ?_⟩
    change (BitVec.ofNat 8 (x.val - y.val)).toNat = x.val - y.val
    rw [BitVec.toNat_ofNat]
    have hx : x.val < 256 := x.bv.isLt
    exact Nat.mod_eq_of_lt (by omega)

private theorem u8_mul_inv {x y z : U8} (h : (x * y : Result U8) = .ok z) :
    z.val = x.val * y.val := by
  change UScalar.mul x y = .ok z at h
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst z; rfl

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

private theorem vec_is_empty_inv {v : alloc.vec.Vec U8} {b : Bool}
    (h : alloc.vec.Vec.is_empty v = .ok b) :
    b = v.val.isEmpty := by
  unfold alloc.vec.Vec.is_empty at h
  simp only [Result.ok.injEq] at h
  rw [← h]
  cases hv : v.val <;> simp [hv]

private theorem slice_is_empty_inv {s : Slice U8} {b : Bool}
    (h : core.slice.Slice.is_empty s = .ok b) :
    b = s.val.isEmpty := by
  unfold core.slice.Slice.is_empty at h
  simp only [Result.ok.injEq] at h
  rw [← h]
  cases hs : s.val <;> simp [hs]

private theorem subBytes_empty {s : Slice U8} {i j : Nat} (h : j ≤ i) :
    subBytes s i j = [] := by
  unfold subBytes
  have : j - i = 0 := by omega
  simp [this, toBytes]

private theorem subBytes_cons {s : Slice U8} {i j : Nat} {b : U8}
    (hlt : i < j) (hget : s.val[i]? = some b) :
    subBytes s i j = toByte b :: subBytes s (i + 1) j := by
  have hi : i < s.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hdrop : s.val.drop i = b :: s.val.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi]
    have hb : s.val[i] = b := Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at hget)
    rw [hb]
  have hsub : j - i = (j - (i + 1)) + 1 := by omega
  unfold subBytes
  rw [hdrop, hsub, List.take_succ_cons]
  rfl

private theorem subBytes_full (s : Slice U8) : subBytes s 0 s.val.length = toBytes s.val := by
  unfold subBytes
  simp

private theorem subBytes_length {s : Slice U8} {i j : Nat} (hi : i ≤ j) (hj : j ≤ s.val.length) :
    (subBytes s i j).length = j - i := by
  unfold subBytes
  rw [toBytes_length, List.length_take, List.length_drop]
  omega

private theorem subBytes_append_elem {s : Slice U8} {i j : Nat} {b : U8}
    (hle : i ≤ j) (hget : s.val[j]? = some b) :
    subBytes s i (j + 1) = subBytes s i j ++ [toByte b] := by
  have hj : j < s.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hjb : s.val[j] = b := Option.some.inj (by rwa [List.getElem?_eq_getElem hj] at hget)
  unfold subBytes
  have hlen : j - i < (s.val.drop i).length := by simp; omega
  have htake : (s.val.drop i).take (j + 1 - i) =
      (s.val.drop i).take (j - i) ++ [(s.val.drop i)[j - i]'hlen] := by
    have : j + 1 - i = (j - i) + 1 := by omega
    rw [this, List.take_succ_eq_append_getElem hlen]
  rw [htake, toBytes_append]
  have hel : (s.val.drop i)[j - i]'hlen = b := by
    rw [List.getElem_drop]
    have hidx : i + (j - i) = j := by omega
    simp [hidx, hjb]
  rw [hel]; rfl

/-! ## 2. Header Ownership Classification (`classify_header`) -/

private theorem ascii_lower_spec (b : U8) {r : U8} (h : transform.ascii_lower b = .ok r) :
    toByte r = asciiLower (toByte b) := by
  unfold transform.ascii_lower at h
  unfold asciiLower
  split at h
  · rename_i hge
    split at h
    · rename_i hle
      have hadd := u8_add_inv h
      have hcond : (65 ≤ toByte b && toByte b ≤ 90) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, toByte_toNat]
        have : (65 : UInt8).toNat = 65 := rfl
        have : (90 : UInt8).toNat = 90 := rfl
        scalar_tac
      simp only [hcond, ↓reduceIte]
      rw [← UInt8.toNat_inj, toByte_toNat, UInt8.toNat_add, toByte_toNat]
      have : (32 : UInt8).toNat = 32 := rfl
      have : (32#u8).val = 32 := rfl
      have : r.val < 256 := r.bv.isLt
      omega
    · rename_i hgt
      simp only [Result.ok.injEq] at h; subst h
      have hcond : (65 ≤ toByte b && toByte b ≤ 90) = false := by
        rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, toByte_toNat]
        have : (65 : UInt8).toNat = 65 := rfl
        have : (90 : UInt8).toNat = 90 := rfl
        scalar_tac
      simp [hcond]
  · rename_i hlt
    simp only [Result.ok.injEq] at h; subst h
    have hcond : (65 ≤ toByte b && toByte b ≤ 90) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, toByte_toNat]
      have : (65 : UInt8).toNat = 65 := rfl
      have : (90 : UInt8).toNat = 90 := rfl
      scalar_tac
    simp [hcond]

private theorem is_header_token_byte_spec (b : U8) {r : Bool}
    (h : transform.is_header_token_byte b = .ok r) :
    r = isHeaderTokenByte (toByte b) := by
  have hiff : isHeaderTokenByte (toByte b) = true ↔
      (48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨
      (97 ≤ b.val ∧ b.val ≤ 122) ∨ b.val = 45 := by
    unfold isHeaderTokenByte
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      UInt8.le_iff_toNat_le, toByte_toNat, toByte_eq_val_iff]
    have : (48 : UInt8).toNat = 48 := rfl
    have : (57 : UInt8).toNat = 57 := rfl
    have : (65 : UInt8).toNat = 65 := rfl
    have : (90 : UInt8).toNat = 90 := rfl
    have : (97 : UInt8).toNat = 97 := rfl
    have : (122 : UInt8).toNat = 122 := rfl
    have : (45 : UInt8).toNat = 45 := rfl
    omega
  apply Bool.eq_iff_iff.mpr
  rw [hiff]
  unfold transform.is_header_token_byte at h
  repeat (split at h <;> try (simp only [Result.ok.injEq] at h; subst h; constructor <;> intro _ <;> scalar_tac))

private theorem is_header_token_loop_spec (hdr : Slice U8) :
    ∀ d (i : Usize), hdr.val.length - i.val = d → i.val ≤ hdr.val.length →
      ∀ r, transform.is_header_token_loop hdr i = .ok r →
        r = (toBytes (hdr.val.drop i.val)).all isHeaderTokenByte := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd hle r hrun
    rw [transform.is_header_token_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < hdr.val.length := by scalar_tac
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      obtain ⟨okb, hokb, hrun⟩ := bind_inv hrun
      have htb := is_header_token_byte_spec b hokb
      have hdrop : hdr.val.drop i.val = b :: hdr.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hilt]
        have hget := read_inv hb
        have heq : hdr.val[i.val] = b := Option.some.inj (by rwa [List.getElem?_eq_getElem hilt] at hget)
        rw [heq]
      split at hrun
      · rename_i hbt
        subst hbt
        obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
        have hi1v : i1.val = i.val + 1 := next_inv hi1
        have hrec := ih (hdr.val.length - i1.val) (by omega) i1 rfl (by omega) r hrun
        rw [hdrop, toBytes, List.map_cons, List.all_cons, ← htb, Bool.true_and]
        simpa [hi1v, toBytes] using hrec
      · rename_i hbf
        simp only [Bool.not_eq_true] at hbf
        simp only [Result.ok.injEq] at hrun
        subst hrun hbf
        rw [hdrop, toBytes, List.map_cons, List.all_cons, ← htb, Bool.false_and]
    · rename_i hge
      have heq : i.val = hdr.val.length := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      simp [heq, toBytes]

private theorem is_header_token_spec (hdr : Slice U8) {r : Bool}
    (h : transform.is_header_token hdr = .ok r) :
    r = isHeaderToken (toBytes hdr.val) := by
  unfold transform.is_header_token at h
  obtain ⟨emp, hemp, h⟩ := bind_inv h
  have hemp' := slice_is_empty_inv hemp
  split at h
  · rename_i ht
    simp only [Result.ok.injEq] at h; subst h ht
    unfold isHeaderToken
    have hnil : hdr.val = [] := List.isEmpty_iff.mp hemp'.symm
    simp [hnil, toBytes]
  · rename_i hf
    simp only [Bool.not_eq_true] at hf; subst hf
    have hloop := is_header_token_loop_spec hdr hdr.val.length 0#usize (by simp) (by simp) r h
    unfold isHeaderToken
    have hne : (toBytes hdr.val).isEmpty = false := by
      cases hn : hdr.val with
      | nil => simp [hn] at hemp'
      | cons _ _ => rfl
    simp [hne, hloop]

private theorem eq_lower_loop_spec (hdr lower : Slice U8) (hlen : hdr.val.length = lower.val.length) :
    ∀ d (i : Usize), hdr.val.length - i.val = d → i.val ≤ hdr.val.length →
      ∀ r, transform.eq_lower_loop hdr lower i = .ok r →
        r = ((toBytes (hdr.val.drop i.val)).map asciiLower == toBytes (lower.val.drop i.val)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd hle r hrun
    rw [transform.eq_lower_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < hdr.val.length := by scalar_tac
      have hilt2 : i.val < lower.val.length := by omega
      obtain ⟨b1, hb1, hrun⟩ := bind_inv hrun
      obtain ⟨lo1, hlo1, hrun⟩ := bind_inv hrun
      obtain ⟨b2, hb2, hrun⟩ := bind_inv hrun
      have hlo_eq := ascii_lower_spec b1 hlo1
      have hd1 : hdr.val.drop i.val = b1 :: hdr.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hilt]
        have hget := read_inv hb1
        have heq : hdr.val[i.val] = b1 := Option.some.inj (by rwa [List.getElem?_eq_getElem hilt] at hget)
        rw [heq]
      have hd2 : lower.val.drop i.val = b2 :: lower.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hilt2]
        have hget := read_inv hb2
        have heq : lower.val[i.val] = b2 := Option.some.inj (by rwa [List.getElem?_eq_getElem hilt2] at hget)
        rw [heq]
      split at hrun
      · rename_i hne
        simp only [Result.ok.injEq] at hrun; subst hrun
        have hne' : lo1 ≠ b2 := bne_iff_ne.mp hne
        have hneq : asciiLower (toByte b1) ≠ toByte b2 := by
          rw [← hlo_eq]; intro he; exact hne' (toByte_eq_iff.mp he)
        rw [hd1, hd2]
        simp [toBytes, hneq]
      · rename_i heq
        have heq' : lo1 = b2 := by
          by_contra hne'
          exact heq (bne_iff_ne.mpr hne')
        obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
        have hi1v : i1.val = i.val + 1 := next_inv hi1
        have hrec := ih (hdr.val.length - i1.val) (by omega) i1 rfl (by omega) r hrun
        rw [hd1, hd2, toBytes, toBytes, List.map_cons, List.map_cons, List.map_cons,
          ← hlo_eq, heq']
        simpa [hi1v, toBytes] using hrec
    · rename_i hge
      have heq1 : i.val = hdr.val.length := by scalar_tac
      have heq2 : i.val = lower.val.length := by omega
      simp only [Result.ok.injEq] at hrun; subst hrun
      rw [heq1, List.drop_length, ← heq1, heq2, List.drop_length]
      rfl

private theorem eq_lower_spec (hdr lower : Slice U8) {r : Bool}
    (h : transform.eq_lower hdr lower = .ok r) :
    r = ((toBytes hdr.val).map asciiLower == toBytes lower.val) := by
  unfold transform.eq_lower at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    have hne' : hdr.len ≠ lower.len := bne_iff_ne.mp hne
    have hlen : hdr.val.length ≠ lower.val.length := by
      intro he; exact hne' (UScalar.eq_of_val_eq (by simpa [Slice.len] using he))
    have hneq : (toBytes hdr.val).map asciiLower ≠ toBytes lower.val := by
      intro he
      have := congrArg List.length he
      simp [toBytes] at this
      exact hlen this
    exact (beq_eq_false_iff_ne.mpr hneq).symm
  · rename_i heq
    have heq' : hdr.len = lower.len := by
      by_contra hne'
      exact heq (bne_iff_ne.mpr hne')
    have hlen : hdr.val.length = lower.val.length := by
      have := congrArg UScalar.val heq'; simpa [Slice.len] using this
    have hloop := eq_lower_loop_spec hdr lower hlen hdr.val.length 0#usize (by simp) (by simp) r h
    simpa using hloop

private theorem has_lower_prefix_loop_spec (hdr pre : Slice U8) (hle_len : pre.val.length ≤ hdr.val.length) :
    ∀ d (i : Usize), pre.val.length - i.val = d → i.val ≤ pre.val.length →
      ∀ r, transform.has_lower_prefix_loop hdr pre i = .ok r →
        r = ((((toBytes hdr.val).map asciiLower).drop i.val).take (pre.val.length - i.val) ==
              (toBytes pre.val).drop i.val) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd hle r hrun
    rw [transform.has_lower_prefix_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < pre.val.length := by scalar_tac
      have hilt1 : i.val < hdr.val.length := by omega
      obtain ⟨b1, hb1, hrun⟩ := bind_inv hrun
      obtain ⟨lo1, hlo1, hrun⟩ := bind_inv hrun
      obtain ⟨b2, hb2, hrun⟩ := bind_inv hrun
      have hlo_eq := ascii_lower_spec b1 hlo1
      have hd1 : hdr.val.drop i.val = b1 :: hdr.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hilt1]
        have hget := read_inv hb1
        have heq : hdr.val[i.val] = b1 := Option.some.inj (by rwa [List.getElem?_eq_getElem hilt1] at hget)
        rw [heq]
      have hd2 : pre.val.drop i.val = b2 :: pre.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hilt]
        have hget := read_inv hb2
        have heq : pre.val[i.val] = b2 := Option.some.inj (by rwa [List.getElem?_eq_getElem hilt] at hget)
        rw [heq]
      have hsub : pre.val.length - i.val = (pre.val.length - (i.val + 1)) + 1 := by omega
      have hmap_drop1 : ((toBytes hdr.val).map asciiLower).drop i.val =
          asciiLower (toByte b1) :: ((toBytes hdr.val).map asciiLower).drop (i.val + 1) := by
        unfold toBytes
        rw [← List.map_drop, ← List.map_drop, ← List.map_drop, ← List.map_drop, hd1]; rfl
      have hmap_drop2 : (toBytes pre.val).drop i.val =
          toByte b2 :: (toBytes pre.val).drop (i.val + 1) := by
        unfold toBytes
        rw [← List.map_drop, ← List.map_drop, hd2]; rfl
      split at hrun
      · rename_i hne
        simp only [Result.ok.injEq] at hrun; subst hrun
        have hne' : lo1 ≠ b2 := bne_iff_ne.mp hne
        have hneq : asciiLower (toByte b1) ≠ toByte b2 := by
          rw [← hlo_eq]; intro he; exact hne' (toByte_eq_iff.mp he)
        rw [hmap_drop1, hmap_drop2, hsub, List.take_succ_cons]
        simp [hneq]
      · rename_i heq
        have heq' : lo1 = b2 := by
          by_contra hne'
          exact heq (bne_iff_ne.mpr hne')
        obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
        have hi1v : i1.val = i.val + 1 := next_inv hi1
        have hrec := ih (pre.val.length - i1.val) (by omega) i1 rfl (by omega) r hrun
        rw [hmap_drop1, hmap_drop2, hsub, List.take_succ_cons, ← hlo_eq, heq']
        simpa [hi1v] using hrec
    · rename_i hge
      have heq : i.val = pre.val.length := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      simp [heq, toBytes]

private theorem has_lower_prefix_spec (hdr pre : Slice U8) {r : Bool}
    (h : transform.has_lower_prefix hdr pre = .ok r) :
    r = hasPrefix (toBytes pre.val) ((toBytes hdr.val).map asciiLower) := by
  unfold transform.has_lower_prefix at h
  dsimp only at h
  unfold hasPrefix
  split at h
  · rename_i hlt
    simp only [Result.ok.injEq] at h; subst h
    have hlt' : hdr.val.length < pre.val.length := by scalar_tac
    have hneq : ((toBytes hdr.val).map asciiLower).take (toBytes pre.val).length ≠ toBytes pre.val := by
      intro he
      have := congrArg List.length he
      simp [toBytes] at this
      omega
    exact (beq_eq_false_iff_ne.mpr hneq).symm
  · rename_i hge
    have hle : pre.val.length ≤ hdr.val.length := by scalar_tac
    have hloop := has_lower_prefix_loop_spec hdr pre hle pre.val.length 0#usize (by simp) (by simp) r h
    simpa [toBytes_length] using hloop

private theorem array_to_slice_toBytes {n : Usize} {xs : List U8} (h : xs.length = n.val) :
    toBytes (Array.to_slice (Array.make n xs h)).val = toBytes xs := by
  simp [Array.to_slice, Array.make, toBytes]

private theorem lift_inv {α : Type} {x y : α} (h : lift x = .ok y) : y = x := by
  unfold lift at h
  simp only [Result.ok.injEq] at h
  exact h.symm

private theorem step_reserved_eq {hdr : Slice U8} {n : Usize} {xs : List U8} {hxs : xs.length = n.val}
    {str : String} {k : Result transform.HeaderClass} {rest : Bool} {r : transform.HeaderClass}
    (hstr : toBytes xs = Path.bytes str)
    (h : (do
      let s ← lift (Array.to_slice (Array.make n xs hxs))
      let b ← transform.eq_lower hdr s
      if b then ok transform.HeaderClass.Reserved else k) = .ok r)
    (hk : k = .ok r → toHeaderClass r = if rest then .reserved else .application) :
    toHeaderClass r =
      if (((toBytes hdr.val).map asciiLower == Path.bytes str) || rest) then .reserved else .application := by
  obtain ⟨s, hs, h⟩ := bind_inv h
  have hseq := lift_inv hs
  subst hseq
  obtain ⟨b, hb, h⟩ := bind_inv h
  have hb' := eq_lower_spec hdr _ hb
  rw [array_to_slice_toBytes, hstr] at hb'
  rw [← hb']
  cases b with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq, Bool.true_or] at h ⊢
    subst h; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
    exact hk h

private theorem step_reserved_pre {hdr : Slice U8} {n : Usize} {xs : List U8} {hxs : xs.length = n.val}
    {str : String} {k : Result transform.HeaderClass} {rest : Bool} {r : transform.HeaderClass}
    (hstr : toBytes xs = Path.bytes str)
    (h : (do
      let s ← lift (Array.to_slice (Array.make n xs hxs))
      let b ← transform.has_lower_prefix hdr s
      if b then ok transform.HeaderClass.Reserved else k) = .ok r)
    (hk : k = .ok r → toHeaderClass r = if rest then .reserved else .application) :
    toHeaderClass r =
      if (hasPrefix (Path.bytes str) ((toBytes hdr.val).map asciiLower) || rest) then .reserved else .application := by
  obtain ⟨s, hs, h⟩ := bind_inv h
  have hseq := lift_inv hs
  subst hseq
  obtain ⟨b, hb, h⟩ := bind_inv h
  have hb' := has_lower_prefix_spec hdr _ hb
  rw [array_to_slice_toBytes, hstr] at hb'
  rw [← hb']
  cases b with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq, Bool.true_or] at h ⊢
    subst h; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
    exact hk h

/-- Extracted `transform::classify_header` agrees identically with `Spec.Transform.classifyHeader`. -/
theorem classify_header_eq (hdr : Slice U8) {r : transform.HeaderClass}
    (h : transform.classify_header hdr = .ok r) :
    toHeaderClass r = classifyHeader (toBytes hdr.val) := by
  unfold transform.classify_header at h
  obtain ⟨tok, htok, h⟩ := bind_inv h
  have htok' := is_header_token_spec hdr htok
  unfold classifyHeader
  rw [← htok']
  cases tok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    subst h; rfl
  | true =>
    simp only [↓reduceIte, Bool.not_true] at h ⊢
    obtain ⟨sc, hsc, h⟩ := bind_inv h
    have hsceq := lift_inv hsc
    subst hsceq
    obtain ⟨bc, hbc, h⟩ := bind_inv h
    have hbc' := eq_lower_spec hdr _ hbc
    rw [array_to_slice_toBytes, show toBytes [99#u8, 111#u8, 111#u8, 107#u8, 105#u8, 101#u8] = Path.bytes "cookie" by decide] at hbc'
    rw [← hbc']
    cases bc with
    | true => simp only [↓reduceIte, Result.ok.injEq] at h ⊢; subst h; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨sa, hsa, h⟩ := bind_inv h
      have hsaeq := lift_inv hsa
      subst hsaeq
      obtain ⟨ba, hba, h⟩ := bind_inv h
      have hba' := eq_lower_spec hdr _ hba
      rw [array_to_slice_toBytes, show toBytes [97#u8, 117#u8, 116#u8, 104#u8, 111#u8, 114#u8, 105#u8, 122#u8, 97#u8, 116#u8, 105#u8, 111#u8, 110#u8] = Path.bytes "authorization" by decide] at hba'
      rw [← hba']
      cases ba with
      | true => simp only [↓reduceIte, Result.ok.injEq] at h ⊢; subst h; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        simp only [reservedExact, reservedPrefixes, List.map_cons, List.map_nil,
          List.contains_cons, List.contains_nil, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_assoc]
        apply step_reserved_eq (str := "host") (by decide) h; intro h
        apply step_reserved_eq (str := "content-length") (by decide) h; intro h
        apply step_reserved_eq (str := "transfer-encoding") (by decide) h; intro h
        apply step_reserved_eq (str := "connection") (by decide) h; intro h
        apply step_reserved_eq (str := "keep-alive") (by decide) h; intro h
        apply step_reserved_eq (str := "upgrade") (by decide) h; intro h
        apply step_reserved_eq (str := "te") (by decide) h; intro h
        apply step_reserved_eq (str := "trailer") (by decide) h; intro h
        apply step_reserved_eq (str := "expect") (by decide) h; intro h
        apply step_reserved_eq (str := "forwarded") (by decide) h; intro h
        apply step_reserved_eq (str := "x-real-ip") (by decide) h; intro h
        apply step_reserved_eq (str := "x-user") (by decide) h; intro h
        apply step_reserved_eq (str := "x-email") (by decide) h; intro h
        apply step_reserved_eq (str := "origin") (by decide) h; intro h
        apply step_reserved_pre (str := "proxy-") (by decide) h; intro h
        apply step_reserved_pre (str := "sec-websocket-") (by decide) h; intro h
        apply step_reserved_pre (str := "x-forwarded-") (by decide) h; intro h
        apply step_reserved_pre (str := "x-auth-request-") (by decide) h; intro h
        -- Final prefix `x-gate-`
        obtain ⟨sg, hsg, h⟩ := bind_inv h
        have hsgeq := lift_inv hsg
        subst hsgeq
        obtain ⟨bg, hbg, h⟩ := bind_inv h
        have hbg' := has_lower_prefix_spec hdr _ hbg
        rw [array_to_slice_toBytes, show toBytes [120#u8, 45#u8, 103#u8, 97#u8, 116#u8, 101#u8, 45#u8] = Path.bytes "x-gate-" by decide] at hbg'
        rw [← hbg']
        cases bg with
        | true => simp only [↓reduceIte, Result.ok.injEq] at h ⊢; subst h; rfl
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h ⊢; subst h; rfl

/-! ## 3. Credential & Header-Value Validation -/

private theorem is_ows_spec (b : U8) {r : Bool} (h : transform.is_ows b = .ok r) :
    r = isOws (toByte b) := by
  have hiff : isOws (toByte b) = true ↔ b.val = 9 ∨ b.val = 32 := by
    unfold isOws
    simp only [Bool.or_eq_true, beq_iff_eq, toByte_eq_val_iff]
    have : (9 : UInt8).toNat = 9 := rfl
    have : (32 : UInt8).toNat = 32 := rfl
    omega
  apply Bool.eq_iff_iff.mpr; rw [hiff]
  unfold transform.is_ows at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h; constructor <;> intro _ <;> scalar_tac
  · simp only [Result.ok.injEq] at h; subst h; constructor <;> intro _ <;> scalar_tac

private theorem is_header_value_byte_spec (b : U8) {r : Bool}
    (h : transform.is_header_value_byte b = .ok r) :
    r = isHeaderValueByte (toByte b) := by
  have hiff : isHeaderValueByte (toByte b) = true ↔
      b.val = 9 ∨ (32 ≤ b.val ∧ b.val ≤ 126) := by
    unfold isHeaderValueByte
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      UInt8.le_iff_toNat_le, toByte_toNat, toByte_eq_val_iff]
    have : (9 : UInt8).toNat = 9 := rfl
    have : (32 : UInt8).toNat = 32 := rfl
    have : (126 : UInt8).toNat = 126 := rfl
    omega
  apply Bool.eq_iff_iff.mpr; rw [hiff]
  unfold transform.is_header_value_byte at h
  repeat (split at h <;> try (simp only [Result.ok.injEq] at h; subst h; constructor <;> intro _ <;> scalar_tac))

private theorem is_query_cred_byte_spec (b : U8) {r : Bool}
    (h : transform.is_query_cred_byte b = .ok r) :
    r = isQueryCredByte (toByte b) := by
  have hiff : isQueryCredByte (toByte b) = true ↔ 32 ≤ b.val ∧ b.val ≠ 127 := by
    unfold isQueryCredByte
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      UInt8.le_iff_toNat_le, toByte_toNat, toByte_eq_val_iff]
    have : (32 : UInt8).toNat = 32 := rfl
    have : (127 : UInt8).toNat = 127 := rfl
    omega
  apply Bool.eq_iff_iff.mpr; rw [hiff]
  unfold transform.is_query_cred_byte at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h; constructor <;> intro _ <;> scalar_tac
  · simp only [Result.ok.injEq] at h; subst h; constructor <;> intro _ <;> scalar_tac

private theorem trimmed_credential_len_spec (raw : Slice U8) {len : Usize}
    (h : transform.trimmed_credential_len raw = .ok len) :
    len.val ≤ raw.val.length ∧
      (toBytes raw.val).take len.val = stripTrailingNewline (toBytes raw.val) := by
  have hrev_last : ∀ (xs : List UInt8),
      (xs.length ≥ 2 ∧ xs[xs.length - 1]? = some 10 ∧ xs[xs.length - 2]? = some 13 →
        stripTrailingNewline xs = xs.take (xs.length - 2)) ∧
      (xs.length ≥ 1 ∧ xs[xs.length - 1]? = some 10 ∧
        ¬(xs.length ≥ 2 ∧ xs[xs.length - 2]? = some 13) →
        stripTrailingNewline xs = xs.take (xs.length - 1)) ∧
      (xs[xs.length - 1]? ≠ some 10 → stripTrailingNewline xs = xs) := by
    intro xs
    unfold stripTrailingNewline
    cases hr : xs.reverse with
    | nil =>
      have hx : xs = [] := List.reverse_eq_nil_iff.mp hr
      subst hx; simp
    | cons a rest =>
      have hxs : xs = rest.reverse ++ [a] := by
        have := congrArg List.reverse hr; simpa using this
      cases rest with
      | nil =>
        have hx : xs = [a] := by simpa using hxs
        subst hx
        refine ⟨by intro ⟨h2, _⟩; simp at h2, ?_, ?_⟩
        · intro ⟨_, h10, _⟩; simp at h10; subst h10; simp
        · intro hne
          simp only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero, ne_eq,
            Option.some.injEq] at hne
          split
          · rename_i r heq; cases heq
          · rename_i r heq; injection heq with h1; exact absurd h1 hne
          · rfl
      | cons b rest2 =>
        have hxs2 : xs = rest2.reverse ++ [b, a] := by
          have := congrArg List.reverse hr; simpa [List.append_assoc] using this
        have hlen2 : xs.length = rest2.length + 2 := by rw [hxs2]; simp
        have hlast2 : xs[xs.length - 1]? = some a := by
          rw [hlen2, hxs2]
          have : rest2.length + 2 - 1 = rest2.reverse.length + 1 := by simp
          rw [this, List.getElem?_append_right (by simp)]; simp
        have hpen : xs[xs.length - 2]? = some b := by
          rw [hlen2, hxs2]
          have : rest2.length + 2 - 2 = rest2.reverse.length := by simp
          rw [this, List.getElem?_append_right (by simp)]; simp
        have htake1 : xs.take (xs.length - 1) = rest2.reverse ++ [b] := by
          rw [hlen2, hxs2]
          have : rest2.length + 2 - 1 = rest2.reverse.length + 1 := by simp
          rw [this, List.take_append]; simp
        have htake2 : xs.take (xs.length - 2) = rest2.reverse := by
          rw [hlen2, hxs2]
          have : rest2.length + 2 - 2 = rest2.reverse.length := by simp
          rw [this, List.take_append_of_le_length (by simp), List.take_length]
        refine ⟨?_, ?_, ?_⟩
        · intro ⟨_, h10, h13⟩
          rw [hlast2] at h10; cases h10
          rw [hpen] at h13; cases h13
          exact htake2.symm
        · intro ⟨_, h10, hnot⟩
          rw [hlast2] at h10; cases h10
          have hbne : b ≠ 13 := fun he => hnot ⟨by omega, by rw [hpen, he]⟩
          split
          · rename_i r heq
            injection heq with _ h2
            injection h2 with hb13 _
            exact absurd hb13 hbne
          · rename_i r heq
            injection heq with _ hr2
            rw [← hr2, List.reverse_cons, htake1]
          · rename_i _ _ hne10
            exact absurd rfl (hne10 (b :: rest2))
        · intro hne
          have hane : a ≠ 10 := fun he => hne (by rw [hlast2, he])
          split
          · rename_i r heq; injection heq with h1; exact absurd h1 hane
          · rename_i r heq; injection heq with h1; exact absurd h1 hane
          · rfl
  have hget_map : ∀ k, k < raw.val.length →
      ∀ b, raw.val[k]? = some b → (toBytes raw.val)[k]? = some (toByte b) := by
    intro k _ b hb; simp [toBytes, hb]
  obtain ⟨hcase2, hcase1, hcase0⟩ := hrev_last (toBytes raw.val)
  unfold transform.trimmed_credential_len at h
  dsimp only at h
  split at h
  · rename_i hge2
    have h2 : raw.val.length ≥ 2 := by scalar_tac
    obtain ⟨nm1, hnm1, h⟩ := bind_inv h
    have hnm1v : nm1.val = raw.val.length - 1 := by
      have := (usize_sub_inv hnm1).2; simpa [Slice.len] using this
    obtain ⟨b1, hb1, h⟩ := bind_inv h
    have hb1g : (toBytes raw.val)[(toBytes raw.val).length - 1]? = some (toByte b1) := by
      rw [toBytes_length]; exact hget_map _ (by omega) b1 (by rw [← hnm1v]; exact read_inv hb1)
    split at h
    · rename_i hb10
      subst hb10
      obtain ⟨nm2, hnm2, h⟩ := bind_inv h
      have hnm2v : nm2.val = raw.val.length - 2 := by
        have := (usize_sub_inv hnm2).2; simpa [Slice.len] using this
      obtain ⟨b2, hb2, h⟩ := bind_inv h
      have hb2g : (toBytes raw.val)[(toBytes raw.val).length - 2]? = some (toByte b2) := by
        rw [toBytes_length]; exact hget_map _ (by omega) b2 (by rw [← hnm2v]; exact read_inv hb2)
      split at h
      · rename_i hb13
        subst hb13
        simp only [Result.ok.injEq] at h; subst h
        refine ⟨by omega, ?_⟩
        rw [hnm2v, ← toBytes_length]
        exact (hcase2 ⟨by rw [toBytes_length]; omega, hb1g, hb2g⟩).symm
      · rename_i hbne13
        split at h
        · obtain ⟨b1', hb1', h⟩ := bind_inv h
          have hb1eq : b1' = 10#u8 := by
            have h1 := read_inv hb1; have h2' := read_inv hb1'
            rw [h1] at h2'; exact (Option.some.inj h2').symm
          subst hb1eq
          simp only [↓reduceIte, Result.ok.injEq] at h; subst h
          refine ⟨by omega, ?_⟩
          rw [hnm1v, ← toBytes_length]
          refine (hcase1 ⟨by rw [toBytes_length]; omega, hb1g, ?_⟩).symm
          rintro ⟨_, h13⟩
          rw [hb2g] at h13
          exact hbne13 (toByte_eq_iff.mp (Option.some.inj h13))
        · rename_i hlt1; exfalso; scalar_tac
    · rename_i hbne10
      split at h
      · obtain ⟨b1', hb1', h⟩ := bind_inv h
        have hb1eq : b1' = b1 := by
          have h1 := read_inv hb1; have h2' := read_inv hb1'
          rw [h1] at h2'; exact (Option.some.inj h2').symm
        subst hb1eq
        simp only [hbne10, ↓reduceIte, Result.ok.injEq] at h; subst h
        refine ⟨by simp [Slice.len], ?_⟩
        have hl : raw.len.val = (toBytes raw.val).length := by simp [Slice.len, toBytes]
        rw [hl, List.take_length]
        refine (hcase0 ?_).symm
        intro h10; rw [hb1g] at h10
        exact hbne10 (toByte_eq_iff.mp (Option.some.inj h10))
      · rename_i hlt1; exfalso; scalar_tac
  · rename_i hlt2
    split at h
    · rename_i hge1
      have h1 : raw.val.length = 1 := by scalar_tac
      obtain ⟨nm1, hnm1, h⟩ := bind_inv h
      have hnm1v : nm1.val = raw.val.length - 1 := by
        have := (usize_sub_inv hnm1).2; simpa [Slice.len] using this
      obtain ⟨b1, hb1, h⟩ := bind_inv h
      have hb1g : (toBytes raw.val)[(toBytes raw.val).length - 1]? = some (toByte b1) := by
        rw [toBytes_length]; exact hget_map _ (by omega) b1 (by rw [← hnm1v]; exact read_inv hb1)
      split at h
      · rename_i hb10
        subst hb10
        simp only [Result.ok.injEq] at h; subst h
        refine ⟨by omega, ?_⟩
        rw [hnm1v, ← toBytes_length]
        exact (hcase1 ⟨by rw [toBytes_length]; omega, hb1g, fun ⟨h2, _⟩ => by rw [toBytes_length] at h2; omega⟩).symm
      · rename_i hbne10
        simp only [Result.ok.injEq] at h; subst h
        refine ⟨by simp [Slice.len], ?_⟩
        have hl : raw.len.val = (toBytes raw.val).length := by simp [Slice.len, toBytes]
        rw [hl, List.take_length]
        refine (hcase0 ?_).symm
        intro h10; rw [hb1g] at h10
        exact hbne10 (toByte_eq_iff.mp (Option.some.inj h10))
    · rename_i hlt1
      have h0 : raw.val.length = 0 := by scalar_tac
      simp only [Result.ok.injEq] at h
      have hl : len.val = 0 := by
        have := congrArg UScalar.val h; simpa [Slice.len, h0] using this.symm
      have hnil : raw.val = [] := List.eq_nil_of_length_eq_zero h0
      rw [hl, hnil]
      simp [toBytes, stripTrailingNewline]

private theorem all_bytes_loop_spec (s : Slice U8) (len : Usize) (_hlen : len.val ≤ s.val.length)
    (pred : U8 → Result Bool) (spec : UInt8 → Bool)
    (hpred : ∀ b r, pred b = .ok r → r = spec (toByte b))
    (loopFn : Usize → Result Bool)
    (heq : ∀ i, loopFn i =
      if i < len then do
        let b ← Slice.index_usize s i
        let okb ← pred b
        if okb then do let i1 ← i + 1#usize; loopFn i1 else ok false
      else ok true) :
    ∀ d (i : Usize), len.val - i.val = d → i.val ≤ len.val →
      ∀ r, loopFn i = .ok r → r = (subBytes s i.val len.val).all spec := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd hle r hrun
    rw [heq i] at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < len.val := by scalar_tac
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      obtain ⟨okb, hokb, hrun⟩ := bind_inv hrun
      have hsp := hpred b okb hokb
      rw [subBytes_cons hilt (read_inv hb), List.all_cons, ← hsp]
      split at hrun
      · rename_i ht; subst ht
        obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
        have hi1v : i1.val = i.val + 1 := next_inv hi1
        have hrec := ih (len.val - i1.val) (by omega) i1 rfl (by omega) r hrun
        simpa [hi1v] using hrec
      · rename_i hf
        simp only [Bool.not_eq_true] at hf; subst hf
        simp only [Result.ok.injEq] at hrun; subst hrun; rfl
    · rename_i hge
      have hi : i.val = len.val := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      rw [subBytes_empty (by omega)]; rfl

/-- Extracted `transform::valid_header_value` agrees identically with `Spec.Transform.validHeaderValue`. -/
theorem valid_header_value_eq (v : Slice U8) {r : Bool}
    (h : transform.valid_header_value v = .ok r) :
    r = validHeaderValue (toBytes v.val) := by
  unfold transform.valid_header_value at h
  obtain ⟨emp, hemp, h⟩ := bind_inv h
  have hemp' := slice_is_empty_inv hemp
  unfold validHeaderValue
  cases emp with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq] at h; subst h
    have hnil : v.val = [] := List.isEmpty_iff.mp hemp'.symm
    simp [hnil, toBytes]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hne : v.val ≠ [] := fun hn => by simp [hn] at hemp'
    obtain ⟨b0, hb0, h⟩ := bind_inv h
    obtain ⟨o0, ho0, h⟩ := bind_inv h
    have ho0' := is_ows_spec b0 ho0
    have hhead : (toBytes v.val).head? = some (toByte b0) := by
      have hg := read_inv hb0
      cases hv : v.val with
      | nil => exact absurd hv hne
      | cons x xs =>
        simp [hv] at hg; subst hg; rfl
    cases o0 with
    | true =>
      simp only [↓reduceIte, Result.ok.injEq] at h; subst h
      rw [hhead]
      cases (toBytes v.val).getLast? <;> simp [← ho0']
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨nm1, hnm1, h⟩ := bind_inv h
      have hnm1v : nm1.val = v.val.length - 1 := by
        have := (usize_sub_inv hnm1).2; simpa [Slice.len] using this
      obtain ⟨blast, hblast, h⟩ := bind_inv h
      obtain ⟨olast, holast, h⟩ := bind_inv h
      have holast' := is_ows_spec blast holast
      have hlast : (toBytes v.val).getLast? = some (toByte blast) := by
        have hg := read_inv hblast
        rw [hnm1v] at hg
        rw [List.getLast?_eq_getElem?, toBytes_length, toBytes, List.getElem?_map, hg]; rfl
      cases olast with
      | true =>
        simp only [↓reduceIte, Result.ok.injEq] at h; subst h
        rw [hhead, hlast]; simp [← holast']
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hloop := all_bytes_loop_spec v v.len (by simp [Slice.len])
          transform.is_header_value_byte isHeaderValueByte
          (fun b r hr => is_header_value_byte_spec b hr)
          (transform.valid_header_value_loop v)
          (fun i => by rw [transform.valid_header_value_loop.eq_def])
          v.len.val 0#usize (by simp) (by simp) r h
        have hvne : (toBytes v.val).isEmpty = false := by
          cases hv : v.val with
          | nil => exact absurd hv hne
          | cons _ _ => rfl
        rw [hvne, hhead, hlast]
        simpa [Slice.len, subBytes_full, ← ho0', ← holast'] using hloop

/-- Extracted `transform::valid_header_prefix` agrees identically with `Spec.Transform.validHeaderPrefix`. -/
theorem valid_header_prefix_eq (p : Slice U8) {r : Bool}
    (h : transform.valid_header_prefix p = .ok r) :
    r = validHeaderPrefix (toBytes p.val) := by
  unfold transform.valid_header_prefix at h
  obtain ⟨emp, hemp, h⟩ := bind_inv h
  have hemp' := slice_is_empty_inv hemp
  unfold validHeaderPrefix
  cases emp with
  | true =>
    simp only [↓reduceIte] at h
    have hnil : p.val = [] := List.isEmpty_iff.mp hemp'.symm
    have hloop := all_bytes_loop_spec p p.len (by simp [Slice.len])
      transform.is_header_value_byte isHeaderValueByte
      (fun b r hr => is_header_value_byte_spec b hr)
      (transform.valid_header_prefix_loop0 p)
      (fun i => by rw [transform.valid_header_prefix_loop0.eq_def])
      p.len.val 0#usize (by simp) (by simp) r h
    rw [hloop]
    have hzero : p.len.val = 0 := by simp [Slice.len, hnil]
    have hsub0 : subBytes p (0#usize).val p.len.val = [] := by
      rw [hzero]; exact subBytes_empty (by simp)
    rw [hsub0, hnil]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hne : p.val ≠ [] := fun hn => by simp [hn] at hemp'
    obtain ⟨b0, hb0, h⟩ := bind_inv h
    obtain ⟨o0, ho0, h⟩ := bind_inv h
    have ho0' := is_ows_spec b0 ho0
    have hhead : (toBytes p.val).head? = some (toByte b0) := by
      have hg := read_inv hb0
      cases hp : p.val with
      | nil => exact absurd hp hne
      | cons x xs => simp [hp] at hg; subst hg; rfl
    cases o0 with
    | true =>
      simp only [↓reduceIte, Result.ok.injEq] at h; subst h
      rw [hhead]; simp [← ho0']
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hloop := all_bytes_loop_spec p p.len (by simp [Slice.len])
        transform.is_header_value_byte isHeaderValueByte
        (fun b r hr => is_header_value_byte_spec b hr)
        (transform.valid_header_prefix_loop1 p)
        (fun i => by rw [transform.valid_header_prefix_loop1.eq_def])
        p.len.val 0#usize (by simp) (by simp) r h
      rw [hhead]
      simpa [Slice.len, subBytes_full, ← ho0'] using hloop

private theorem option_bytes_loop_spec (s : Slice U8) (len : Usize) (_hlen : len.val ≤ s.val.length)
    (pred : U8 → Result Bool) (spec : UInt8 → Bool)
    (hpred : ∀ b r, pred b = .ok r → r = spec (toByte b))
    (loopFn : Usize → Result (Option Usize))
    (heq : ∀ i, loopFn i =
      if i < len then do
        let b ← Slice.index_usize s i
        let okb ← pred b
        if okb then do let i1 ← i + 1#usize; loopFn i1 else ok none
      else ok (some len)) :
    ∀ d (i : Usize), len.val - i.val = d → i.val ≤ len.val →
      ∀ r, loopFn i = .ok r →
        r = if (subBytes s i.val len.val).all spec then some len else none := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd hle r hrun
    rw [heq i] at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < len.val := by scalar_tac
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      obtain ⟨okb, hokb, hrun⟩ := bind_inv hrun
      have hsp := hpred b okb hokb
      rw [subBytes_cons hilt (read_inv hb), List.all_cons, ← hsp]
      split at hrun
      · rename_i ht; subst ht
        obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
        have hi1v : i1.val = i.val + 1 := next_inv hi1
        have hrec := ih (len.val - i1.val) (by omega) i1 rfl (by omega) r hrun
        simpa [hi1v] using hrec
      · rename_i hf
        simp only [Bool.not_eq_true] at hf; subst hf
        simp only [Result.ok.injEq] at hrun; subst hrun; rfl
    · rename_i hge
      have hi : i.val = len.val := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      rw [subBytes_empty (by omega)]; rfl

/-- Extracted `transform::validate_credential_len` agrees identically with `Spec.Transform.validateCredential`. -/
theorem validate_credential_len_eq (raw : Slice U8) (forHeader : Bool) {res : Option Usize}
    (h : transform.validate_credential_len raw forHeader = .ok res) :
    res.map (fun n => (toBytes raw.val).take n.val) =
      validateCredential (toBytes raw.val) forHeader := by
  unfold transform.validate_credential_len at h
  obtain ⟨len, hlen, h⟩ := bind_inv h
  obtain ⟨hlen_le, htrim⟩ := trimmed_credential_len_spec raw hlen
  have hs_len : (stripTrailingNewline (toBytes raw.val)).length = len.val := by
    rw [← htrim, List.length_take, toBytes_length]; omega
  unfold validateCredential
  split at h
  · rename_i hz
    simp only [Result.ok.injEq] at h; subst h
    have hlv : len.val = 0 := by have := congrArg UScalar.val hz; simpa using this
    have hemp : (stripTrailingNewline (toBytes raw.val)).isEmpty = true :=
      List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero (by omega))
    simp [hemp]
  · rename_i hnz
    have hpos : 0 < len.val := by
      have : len.val ≠ 0 := fun h0 => hnz (UScalar.eq_of_val_eq h0)
      omega
    have hne : (stripTrailingNewline (toBytes raw.val)).isEmpty = false := by
      cases hs : stripTrailingNewline (toBytes raw.val) with
      | nil => rw [hs] at hs_len; simp at hs_len; omega
      | cons _ _ => rfl
    split at h
    · rename_i hgt
      simp only [Result.ok.injEq] at h; subst h
      have hgt' : maxCredentialBytes < len.val := by
        unfold maxCredentialBytes
        have : transform.MAX_CREDENTIAL_BYTES.val = 4096 := by simp [transform.MAX_CREDENTIAL_BYTES]
        scalar_tac
      simp [hne, hs_len, hgt']
    · rename_i hle_max
      have hle' : len.val ≤ maxCredentialBytes := by
        unfold maxCredentialBytes
        have : transform.MAX_CREDENTIAL_BYTES.val = 4096 := by simp [transform.MAX_CREDENTIAL_BYTES]
        scalar_tac
      have hnotgt : ¬(stripTrailingNewline (toBytes raw.val)).length > maxCredentialBytes := by omega
      simp only [hne, hnotgt, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have hsub_eq : subBytes raw 0 len.val = stripTrailingNewline (toBytes raw.val) := by
        unfold subBytes; simpa [toBytes, List.map_take] using htrim
      cases forHeader with
      | true =>
        simp only [↓reduceIte] at h ⊢
        obtain ⟨b0, hb0, h⟩ := bind_inv h
        obtain ⟨o0, ho0, h⟩ := bind_inv h
        have ho0' := is_ows_spec b0 ho0
        have hhead : (stripTrailingNewline (toBytes raw.val)).head? = some (toByte b0) := by
          rw [← htrim]
          have hg := read_inv hb0
          cases hr : raw.val with
          | nil => rw [hr] at hlen_le; simp at hlen_le; omega
          | cons x xs =>
            simp [hr] at hg; subst hg
            have : len.val = (len.val - 1) + 1 := by omega
            rw [this]; simp [toBytes]
        unfold validHeaderValue
        cases o0 with
        | true =>
          simp only [↓reduceIte, Result.ok.injEq] at h; subst h
          rw [hhead]
          cases (stripTrailingNewline (toBytes raw.val)).getLast? <;> simp [← ho0']
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨lm1, hlm1, h⟩ := bind_inv h
          have hlm1v : lm1.val = len.val - 1 := (usize_sub_inv hlm1).2
          obtain ⟨blast, hblast, h⟩ := bind_inv h
          obtain ⟨olast, holast, h⟩ := bind_inv h
          have holast' := is_ows_spec blast holast
          have hlast : (stripTrailingNewline (toBytes raw.val)).getLast? = some (toByte blast) := by
            rw [List.getLast?_eq_getElem?, hs_len, ← htrim, List.getElem?_take_of_lt (by omega),
              toBytes, List.getElem?_map]
            have hg := read_inv hblast
            rw [hlm1v] at hg; rw [hg]; rfl
          cases olast with
          | true =>
            simp only [↓reduceIte, Result.ok.injEq] at h; subst h
            rw [hhead, hlast]; simp [← holast']
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hloop := option_bytes_loop_spec raw len hlen_le
              transform.is_header_value_byte isHeaderValueByte
              (fun b r hr => is_header_value_byte_spec b hr)
              (transform.validate_credential_len_loop0 raw len)
              (fun i => by rw [transform.validate_credential_len_loop0.eq_def])
              len.val 0#usize (by simp) (by simp) res h
            have h0v : (0#usize).val = 0 := rfl
            rw [hloop, h0v, hsub_eq, hne, hhead, hlast]
            cases (stripTrailingNewline (toBytes raw.val)).all isHeaderValueByte <;>
              simp [htrim, ← ho0', ← holast']
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hloop := option_bytes_loop_spec raw len hlen_le
          transform.is_query_cred_byte isQueryCredByte
          (fun b r hr => is_query_cred_byte_spec b hr)
          (transform.validate_credential_len_loop1 raw len)
          (fun i => by rw [transform.validate_credential_len_loop1.eq_def])
          len.val 0#usize (by simp) (by simp) res h
        have h0v : (0#usize).val = 0 := rfl
        rw [hloop, h0v, hsub_eq]
        cases (stripTrailingNewline (toBytes raw.val)).all isQueryCredByte <;> simp [htrim]

/-! ## 4. Component Percent-Encoding (`percent_encode_component`) -/

private theorem is_unreserved_spec (b : U8) {r : Bool} (h : transform.is_unreserved b = .ok r) :
    r = Path.unreserved (toByte b) := by
  have hiff : Path.unreserved (toByte b) = true ↔
      (48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨
      (97 ≤ b.val ∧ b.val ≤ 122) ∨ b.val = 45 ∨ b.val = 46 ∨ b.val = 95 ∨ b.val = 126 := by
    simp only [Path.unreserved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      UInt8.le_iff_toNat_le, toByte_toNat, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq, toByte_eq_val_iff]
    have : (48 : UInt8).toNat = 48 := rfl
    have : (57 : UInt8).toNat = 57 := rfl
    have : (65 : UInt8).toNat = 65 := rfl
    have : (90 : UInt8).toNat = 90 := rfl
    have : (97 : UInt8).toNat = 97 := rfl
    have : (122 : UInt8).toNat = 122 := rfl
    have : (45 : UInt8).toNat = 45 := rfl
    have : (46 : UInt8).toNat = 46 := rfl
    have : (95 : UInt8).toNat = 95 := rfl
    have : (126 : UInt8).toNat = 126 := rfl
    omega
  apply Bool.eq_iff_iff.mpr; rw [hiff]
  unfold transform.is_unreserved at h
  repeat (split at h <;> try (simp only [Result.ok.injEq] at h; subst h; constructor <;> intro _ <;> scalar_tac))

private theorem hex_upper_spec (n : U8) {r : U8} (hn : n.val < 16)
    (h : transform.hex_upper n = .ok r) :
    toByte r = Path.hex n.val := by
  unfold transform.hex_upper at h
  unfold Path.hex
  split at h
  · rename_i hlt
    have hlt' : n.val < 10 := by scalar_tac
    have hadd := u8_add_inv h
    simp only [hlt', ↓reduceIte]
    rw [← UInt8.toNat_inj, toByte_toNat, UInt8.toNat_ofNat']
    have : (48#u8).val = 48 := rfl
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rename_i hge
    have hge' : ¬(n.val < 10) := by scalar_tac
    have hadd := u8_add_inv h
    simp only [hge', ↓reduceIte]
    rw [← UInt8.toNat_inj, toByte_toNat, UInt8.toNat_ofNat']
    have : (55#u8).val = 55 := rfl
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem hex_digit_spec (c : U8) {r : Option U8} (h : transform.hex_digit c = .ok r) :
    r.map (fun d => d.val) = Path.digit (toByte c) := by
  unfold transform.hex_digit at h
  unfold Path.digit
  rw [toByte_toNat]
  split at h
  · split at h
    · obtain ⟨d, hd, h⟩ := bind_inv h
      simp only [Result.ok.injEq] at h; subst h
      have hdv := (u8_sub_inv hd).2
      have h48 : (48#u8).val = 48 := rfl
      have hcond : 48 ≤ c.val ∧ c.val ≤ 57 := by scalar_tac
      simp [hcond, hdv, h48]
    · split at h
      · split at h
        · obtain ⟨d, hd, h⟩ := bind_inv h
          simp only [Result.ok.injEq] at h; subst h
          have hdv := (u8_sub_inv hd).2
          have h55 : (55#u8).val = 55 := rfl
          have h1 : ¬(48 ≤ c.val ∧ c.val ≤ 57) := by scalar_tac
          have h2 : 65 ≤ c.val ∧ c.val ≤ 70 := by scalar_tac
          simp [h1, h2, hdv, h55]
        · split at h
          · split at h
            · obtain ⟨d, hd, h⟩ := bind_inv h
              simp only [Result.ok.injEq] at h; subst h
              have hdv := (u8_sub_inv hd).2
              have h87 : (87#u8).val = 87 := rfl
              have h1 : ¬(48 ≤ c.val ∧ c.val ≤ 57) := by scalar_tac
              have h2 : ¬(65 ≤ c.val ∧ c.val ≤ 70) := by scalar_tac
              have h3 : 97 ≤ c.val ∧ c.val ≤ 102 := by scalar_tac
              simp [h1, h2, h3, hdv, h87]
            · simp only [Result.ok.injEq] at h; subst h
              have h1 : ¬(48 ≤ c.val ∧ c.val ≤ 57) := by scalar_tac
              have h2 : ¬(65 ≤ c.val ∧ c.val ≤ 70) := by scalar_tac
              have h3 : ¬(97 ≤ c.val ∧ c.val ≤ 102) := by scalar_tac
              simp [h1, h2, h3]
          · simp only [Result.ok.injEq] at h; subst h
            have h1 : ¬(48 ≤ c.val ∧ c.val ≤ 57) := by scalar_tac
            have h2 : ¬(65 ≤ c.val ∧ c.val ≤ 70) := by scalar_tac
            have h3 : ¬(97 ≤ c.val ∧ c.val ≤ 102) := by scalar_tac
            simp [h1, h2, h3]
      · split at h
        · split at h
          · obtain ⟨d, hd, h⟩ := bind_inv h
            simp only [Result.ok.injEq] at h; subst h
            have hdv := (u8_sub_inv hd).2
            have h1 : ¬(48 ≤ c.val ∧ c.val ≤ 57) := by scalar_tac
            have h2 : ¬(65 ≤ c.val ∧ c.val ≤ 70) := by scalar_tac
            have h3 : 97 ≤ c.val ∧ c.val ≤ 102 := by scalar_tac
            have h87 : (87#u8).val = 87 := rfl
            simp [h1, h2, h3, hdv, h87]
          · simp only [Result.ok.injEq] at h; subst h
            have h1 : ¬(48 ≤ c.val ∧ c.val ≤ 57) := by scalar_tac
            have h2 : ¬(65 ≤ c.val ∧ c.val ≤ 70) := by scalar_tac
            have h3 : ¬(97 ≤ c.val ∧ c.val ≤ 102) := by scalar_tac
            simp [h1, h2, h3]
        · simp only [Result.ok.injEq] at h; subst h
          have h1 : ¬(48 ≤ c.val ∧ c.val ≤ 57) := by scalar_tac
          have h2 : ¬(65 ≤ c.val ∧ c.val ≤ 70) := by scalar_tac
          have h3 : ¬(97 ≤ c.val ∧ c.val ≤ 102) := by scalar_tac
          simp [h1, h2, h3]
  · split at h
    · split at h
      · exfalso; scalar_tac
      · exfalso; scalar_tac
    · split at h
      · exfalso; scalar_tac
      · simp only [Result.ok.injEq] at h; subst h
        have h1 : ¬(48 ≤ c.val ∧ c.val ≤ 57) := by scalar_tac
        have h2 : ¬(65 ≤ c.val ∧ c.val ≤ 70) := by scalar_tac
        have h3 : ¬(97 ≤ c.val ∧ c.val ≤ 102) := by scalar_tac
        simp [h1, h2, h3]

private theorem percent_encode_component_loop_spec (val : Slice U8) :
    ∀ d (out : alloc.vec.Vec U8) (i : Usize),
      val.val.length - i.val = d → i.val ≤ val.val.length →
      ∀ res, transform.percent_encode_component_loop val out i = .ok res →
        toBytes res.val = toBytes out.val ++ encodeComponent (toBytes (val.val.drop i.val)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro out i hd hle res hrun
    rw [transform.percent_encode_component_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < val.val.length := by scalar_tac
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      obtain ⟨unres, hunres, hrun⟩ := bind_inv hrun
      obtain ⟨out1, hout1, hrun⟩ := bind_inv hrun
      obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
      have hi1v : i1.val = i.val + 1 := next_inv hi1
      have hunres' := is_unreserved_spec b hunres
      have hdrop : val.val.drop i.val = b :: val.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hilt]
        have hget := read_inv hb
        have heq : val.val[i.val] = b :=
          Option.some.inj (by rwa [List.getElem?_eq_getElem hilt] at hget)
        rw [heq]
      have hout1_bytes :
          toBytes out1.val =
            toBytes out.val ++
              (if Path.unreserved (toByte b) then [toByte b] else Path.escape (toByte b)) := by
        rw [← hunres']
        cases unres with
        | true =>
          simp only [↓reduceIte] at hout1 ⊢
          have hp := vec_push_inv hout1
          rw [hp, toBytes_append]; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hout1 ⊢
          obtain ⟨out2, hout2, hout1⟩ := bind_inv hout1
          obtain ⟨hiN, hhiN, hout1⟩ := bind_inv hout1
          obtain ⟨hiC, hhiC, hout1⟩ := bind_inv hout1
          obtain ⟨out3, hout3, hout1⟩ := bind_inv hout1
          obtain ⟨loN, hloN, hout1⟩ := bind_inv hout1
          obtain ⟨loC, hloC, hout1⟩ := bind_inv hout1
          have hp2 := vec_push_inv hout2
          have hp3 := vec_push_inv hout3
          have hp1 := vec_push_inv hout1
          have hhi_val : hiN.val = b.val / 16 := by
            have := (u8_div_inv hhiN).2; simpa using this
          have hlo_val : loN.val = b.val % 16 := by
            have := (u8_rem_inv hloN).2; simpa using this
          have hb_lt : b.val < 256 := b.bv.isLt
          have hhi_spec := hex_upper_spec hiN (by omega) hhiC
          have hlo_spec := hex_upper_spec loN (by omega) hloC
          rw [hp1, hp3, hp2, toBytes_append, toBytes_append, toBytes_append]
          simp only [List.append_assoc, toBytes, List.map_cons, List.map_nil]
          rw [hhi_spec, hlo_spec, hhi_val, hlo_val]
          unfold Path.escape
          rw [toByte_toNat]
          rfl
      have hrec := ih (val.val.length - i1.val) (by omega) out1 i1 rfl (by omega) res hrun
      rw [hrec, hout1_bytes, hi1v, hdrop]
      simp [encodeComponent, toBytes, List.append_assoc]
    · rename_i hge
      have hi : i.val = val.val.length := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      simp [hi, toBytes, encodeComponent]

/-- Extracted `transform::percent_encode_component` agrees identically with
    `Spec.Transform.encodeComponent`. -/
theorem percent_encode_component_eq (val : Slice U8) {out : alloc.vec.Vec U8}
    (h : transform.percent_encode_component val = .ok out) :
    toBytes out.val = encodeComponent (toBytes val.val) := by
  unfold transform.percent_encode_component at h
  have hloop := percent_encode_component_loop_spec val val.val.length
    (alloc.vec.Vec.new U8) 0#usize (by simp) (by simp) out h
  simpa [alloc.vec.Vec.new, toBytes] using hloop

/-! ## 5. Query Retention (`retain_query`) -/

private theorem find_byte_loop_spec (s : Slice U8) (stop : Usize) (needle : U8)
    (_hstop : stop.val ≤ s.val.length) :
    ∀ d (i : Usize), stop.val - i.val = d → i.val ≤ stop.val →
      ∀ r, transform.find_byte_loop s stop needle i = .ok r →
        i.val ≤ r.val ∧ r.val ≤ stop.val ∧
        (∀ b ∈ subBytes s i.val r.val, b ≠ toByte needle) ∧
        (r.val < stop.val → s.val[r.val]? = some needle) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd hle r hrun
    rw [transform.find_byte_loop.eq_def] at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < stop.val := by scalar_tac
      obtain ⟨b, hb, hrun1⟩ := bind_inv hrun
      have hget := read_inv hb
      split at hrun1
      · rename_i heq
        subst b
        simp only [Result.ok.injEq] at hrun1; subst hrun1
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [subBytes_empty (Nat.le_refl _)]; intro _ hx; cases hx
        · intro _; exact hget
      · rename_i hne
        obtain ⟨i1, hi1, hrun2⟩ := bind_inv hrun1
        have hi1v : i1.val = i.val + 1 := next_inv hi1
        obtain ⟨h1, h2, h3, h4⟩ := ih (stop.val - i1.val) (by omega) i1 rfl (by omega) r hrun2
        refine ⟨by omega, h2, ?_, h4⟩
        intro x hx
        rw [subBytes_cons (by omega) hget] at hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · intro he; exact hne (toByte_eq_iff.mp he)
        · exact h3 x (by simpa [hi1v] using hx)
    · rename_i hge
      have hi : i.val = stop.val := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [subBytes_empty (by omega)]; intro _ hx; cases hx

private theorem subBytes_split {s : Slice U8} {i k j : Nat}
    (hik : i ≤ k) (hkj : k ≤ j) :
    subBytes s i j = subBytes s i k ++ subBytes s k j := by
  unfold subBytes
  rw [← toBytes_append]
  congr 1
  have h1 : j - i = (k - i) + (j - k) := by omega
  rw [h1, List.take_add, List.drop_drop]
  have h2 : i + (k - i) = k := by omega
  rw [h2]

private theorem fieldName_eq_of_find_61 {s : Slice U8} {pos name_end seg_end : Nat}
    (h1 : pos ≤ name_end) (h2 : name_end ≤ seg_end)
    (hno : ∀ b ∈ subBytes s pos name_end, b ≠ 61)
    (hsep : name_end < seg_end → s.val[name_end]? = some 61#u8) :
    fieldName (subBytes s pos seg_end) = subBytes s pos name_end := by
  unfold fieldName
  rw [subBytes_split h1 h2]
  have hall : ∀ b ∈ subBytes s pos name_end, (b != 61) = true := by
    intro b hb; exact bne_iff_ne.mpr (hno b hb)
  have htw_append : ∀ (xs ys : Path.Bytes),
      (∀ b ∈ xs, (b != 61) = true) →
      (xs ++ ys).takeWhile (· != 61) = xs ++ ys.takeWhile (· != 61) := by
    intro xs ys hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := hxs x (by simp)
      simp [hx, ih (fun b hb => hxs b (by simp [hb]))]
  rw [htw_append _ _ hall]
  by_cases hlt : name_end < seg_end
  · have hcons := subBytes_cons hlt (hsep hlt)
    rw [hcons, List.takeWhile_cons]
    have : (toByte 61#u8 != 61) = false := rfl
    simp [this]
  · have heq : name_end = seg_end := by omega
    rw [heq, subBytes_empty (Nat.le_refl _)]
    simp

private theorem splitOnPPrepend_no_match {α : Type} (p : α → Bool) :
    ∀ (pre acc : List α), (∀ b ∈ pre, p b = false) →
      List.splitOnPPrepend p pre acc = [acc.reverse ++ pre] := by
  intro pre
  induction pre with
  | nil => intro acc _; simp [List.splitOnPPrepend]
  | cons x xs ih =>
    intro acc hno
    have hx := hno x (by simp)
    rw [List.splitOnPPrepend, hx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih (x :: acc) (fun b hb => hno b (by simp [hb]))]
    simp [List.append_assoc]

private theorem splitOnPPrepend_split {α : Type} (p : α → Bool) :
    ∀ (pre : List α) (a : α) (rest acc : List α),
      (∀ b ∈ pre, p b = false) → p a = true →
      List.splitOnPPrepend p (pre ++ a :: rest) acc =
        (acc.reverse ++ pre) :: List.splitOnPPrepend p rest [] := by
  intro pre
  induction pre with
  | nil =>
    intro a rest acc _ ha
    simp [List.splitOnPPrepend, ha]
  | cons x xs ih =>
    intro a rest acc hno ha
    have hx := hno x (by simp)
    simp only [List.cons_append]
    rw [List.splitOnPPrepend, hx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih a rest (x :: acc) (fun b hb => hno b (by simp [hb])) ha]
    simp [List.append_assoc]

private theorem splitAmp_no_amp {pre : Path.Bytes} (hno : ∀ b ∈ pre, b ≠ 38) :
    splitAmp pre = if pre.isEmpty then [] else [pre] := by
  unfold splitAmp
  have hsp : pre.splitOn 38 = [pre] := by
    change List.splitOnPPrepend (· == 38) pre [] = [pre]
    have hno' : ∀ b ∈ pre, (b == 38) = false := fun b hb => beq_false_of_ne (hno b hb)
    simpa using splitOnPPrepend_no_match (· == 38) pre [] hno'
  rw [hsp]
  cases pre <;> simp

private theorem splitAmp_cons_amp {pre rest : Path.Bytes} (hno : ∀ b ∈ pre, b ≠ 38) :
    splitAmp (pre ++ 38 :: rest) = (if pre.isEmpty then [] else [pre]) ++ splitAmp rest := by
  unfold splitAmp
  have hsp : (pre ++ 38 :: rest).splitOn 38 = pre :: rest.splitOn 38 := by
    change List.splitOnPPrepend (· == 38) (pre ++ 38 :: rest) [] = pre :: List.splitOnPPrepend (· == 38) rest []
    have hno' : ∀ b ∈ pre, (b == 38) = false := fun b hb => beq_false_of_ne (hno b hb)
    simpa using splitOnPPrepend_split (· == 38) pre 38 rest [] hno' (by decide)
  rw [hsp]
  cases pre <;> simp

private theorem splitAmp_subBytes_step {s : Slice U8} {pos seg_end n : Nat}
    (h1 : pos ≤ seg_end) (h2 : seg_end ≤ n) (hn : n ≤ s.val.length)
    (hno : ∀ b ∈ subBytes s pos seg_end, b ≠ 38)
    (hsep : seg_end < n → s.val[seg_end]? = some 38#u8) :
    splitAmp (subBytes s pos n) =
      (if seg_end > pos then [subBytes s pos seg_end] else []) ++
      (if seg_end < n then splitAmp (subBytes s (seg_end + 1) n) else []) := by
  have hemp : (subBytes s pos seg_end).isEmpty = !decide (seg_end > pos) := by
    have hlen := subBytes_length (s := s) h1 (by omega)
    cases hsub : subBytes s pos seg_end with
    | nil =>
      rw [hsub] at hlen; simp at hlen
      have : ¬(seg_end > pos) := by omega
      simp [this]
    | cons _ _ =>
      rw [hsub] at hlen
      simp only [List.length_cons] at hlen
      have : seg_end > pos := by omega
      simp [this]
  by_cases hlt : seg_end < n
  · have hsplit : subBytes s pos n = subBytes s pos seg_end ++ 38 :: subBytes s (seg_end + 1) n := by
      rw [subBytes_split h1 h2, subBytes_cons hlt (hsep hlt)]; rfl
    rw [hsplit, splitAmp_cons_amp hno, hemp]
    simp only [hlt, ↓reduceIte]
    by_cases hgt : seg_end > pos <;> simp [hgt]
  · have heq : seg_end = n := by omega
    subst heq
    rw [splitAmp_no_amp hno, hemp]
    simp only [Nat.lt_irrefl, ↓reduceIte, List.append_nil]
    by_cases hgt : seg_end > pos <;> simp [hgt]

private theorem validate_raw_name_range_loop_spec (q : Slice U8) (stop : Usize)
    (hstop : stop.val ≤ q.val.length) :
    ∀ d (i : Usize), stop.val - i.val = d → i.val ≤ stop.val →
      ∀ r, transform.validate_raw_name_range_loop q stop i = .ok r →
        r = (decodeOne (subBytes q i.val stop.val)).isSome := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd hle r hrun
    rw [transform.validate_raw_name_range_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < stop.val := by scalar_tac
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      have hget := read_inv hb
      rw [subBytes_cons hilt hget, decodeOne.eq_def]
      split at hrun
      · rename_i hb37
        subst hb37
        have h37 : toByte 37#u8 = 37 := rfl
        simp only [h37, ↓reduceIte]
        obtain ⟨rem, hrem, hrun⟩ := bind_inv hrun
        have hremv : rem.val = stop.val - i.val := (usize_sub_inv hrem).2
        split at hrun
        · rename_i hlt3
          have hrem3 : stop.val - i.val < 3 := by scalar_tac
          simp only [Result.ok.injEq] at hrun; subst hrun
          have hlen : (subBytes q (i.val + 1) stop.val).length < 2 := by
            rw [subBytes_length (by omega) hstop]; omega
          cases hs1 : subBytes q (i.val + 1) stop.val with
          | nil => rfl
          | cons a rest1 =>
            cases rest1 with
            | nil => rfl
            | cons c rest2 => rw [hs1] at hlen; simp at hlen
        · rename_i hge3
          have hrem3 : 3 ≤ stop.val - i.val := by scalar_tac
          obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
          have hi1v : i1.val = i.val + 1 := next_inv hi1
          obtain ⟨b1, hb1, hrun⟩ := bind_inv hrun
          obtain ⟨o1, ho1, hrun⟩ := bind_inv hrun
          have hget1 : q.val[i.val + 1]? = some b1 := by rw [← hi1v]; exact read_inv hb1
          have hd1 := hex_digit_spec b1 ho1
          have hcons1 : subBytes q (i.val + 1) stop.val = toByte b1 :: subBytes q (i.val + 2) stop.val :=
            subBytes_cons (by omega) hget1
          split at hrun
          · rename_i hnone1
            simp only [Result.ok.injEq] at hrun; subst hrun
            have ho1n : o1 = none := by
              unfold core.option.Option.is_none at hnone1
              cases o1 <;> simp_all
            subst ho1n
            rw [hcons1]
            have hlt2 : i.val + 2 < stop.val := by omega
            have hne2 : (subBytes q (i.val + 2) stop.val).length > 0 := by
              rw [subBytes_length (by omega) hstop]; omega
            cases hs2 : subBytes q (i.val + 2) stop.val with
            | nil => rw [hs2] at hne2; simp at hne2
            | cons c rest2 =>
              simp only [Path.decode, ← hd1, Option.map_none]
              rfl
          · rename_i hsome1
            obtain ⟨d1, hd1eq⟩ : ∃ d1, o1 = some d1 := by
              unfold core.option.Option.is_none at hsome1
              cases o1 with
              | none => simp at hsome1
              | some d1 => exact ⟨d1, rfl⟩
            subst hd1eq
            obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
            have hi2v : i2.val = i.val + 2 := by
              have := (UScalar.add_spec (x := i) (y := 2#usize))
              -- Use direct inversion for i + 2#usize
              change UScalar.add i 2#usize = .ok i2 at hi2
              unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hi2
              split at hi2 <;> simp at hi2
              subst i2; rfl
            obtain ⟨b2, hb2, hrun⟩ := bind_inv hrun
            obtain ⟨o2, ho2, hrun⟩ := bind_inv hrun
            have hget2 : q.val[i.val + 2]? = some b2 := by rw [← hi2v]; exact read_inv hb2
            have hd2 := hex_digit_spec b2 ho2
            have hcons2 : subBytes q (i.val + 2) stop.val = toByte b2 :: subBytes q (i.val + 3) stop.val :=
              subBytes_cons (by omega) hget2
            rw [hcons1, hcons2]
            split at hrun
            · rename_i hnone2
              simp only [Result.ok.injEq] at hrun; subst hrun
              have ho2n : o2 = none := by
                unfold core.option.Option.is_none at hnone2
                cases o2 <;> simp_all
              subst ho2n
              simp only [Path.decode, ← hd1, ← hd2, Option.map_some, Option.map_none]
              rfl
            · rename_i hsome2
              obtain ⟨d2, hd2eq⟩ : ∃ d2, o2 = some d2 := by
                unfold core.option.Option.is_none at hsome2
                cases o2 with
                | none => simp at hsome2
                | some d2 => exact ⟨d2, rfl⟩
              subst hd2eq
              obtain ⟨i3, hi3, hrun⟩ := bind_inv hrun
              have hi3v : i3.val = i.val + 3 := by
                change UScalar.add i 3#usize = .ok i3 at hi3
                unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hi3
                split at hi3 <;> simp at hi3
                subst i3; rfl
              have hrec := ih (stop.val - i3.val) (by omega) i3 rfl (by omega) r hrun
              have hdec : Path.decode (toByte b1) (toByte b2) = some (UInt8.ofNat (16 * d1.val + d2.val)) := by
                simp only [Path.decode, ← hd1, ← hd2, Option.map_some]
                rfl
              rw [hrec, hi3v]
              dsimp only
              rw [hdec]
              dsimp only [Bind.bind, Option.bind]
              cases decodeOne (subBytes q (i.val + 3) stop.val) <;> rfl
      · rename_i hbne37
        have hne37 : toByte b ≠ 37 := fun he => hbne37 (toByte_eq_iff.mp he)
        simp only [hne37, ↓reduceIte]
        obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
        have hi1v : i1.val = i.val + 1 := next_inv hi1
        have hrec := ih (stop.val - i1.val) (by omega) i1 rfl (by omega) r hrun
        rw [hrec, hi1v]
        cases decodeOne (subBytes q (i.val + 1) stop.val) <;> rfl
    · rename_i hge
      have hi : i.val = stop.val := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      rw [subBytes_empty (by omega)]; rfl

private theorem validate_raw_name_range_spec (q : Slice U8) (start stop : Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ q.val.length) {r : Bool}
    (h : transform.validate_raw_name_range q start stop = .ok r) :
    r = (!(subBytes q start.val stop.val).isEmpty && (decodeOne (subBytes q start.val stop.val)).isSome) := by
  unfold transform.validate_raw_name_range at h
  split at h
  · rename_i hge
    simp only [Result.ok.injEq] at h; subst h
    have heq : start.val = stop.val := by scalar_tac
    rw [subBytes_empty (by omega)]; rfl
  · rename_i hlt
    have hlt' : start.val < stop.val := by scalar_tac
    dsimp only at h
    split at h
    · rename_i hgt; exfalso; scalar_tac
    · have hloop := validate_raw_name_range_loop_spec q stop h2
        (stop.val - start.val) start rfl h1 r h
      have hne : (subBytes q start.val stop.val).isEmpty = false := by
        have hlen := subBytes_length (s := q) h1 h2
        cases hsub : subBytes q start.val stop.val with
        | nil => rw [hsub] at hlen; simp at hlen; omega
        | cons _ _ => rfl
      simp [hne, hloop]

private theorem decodeOne_cons_ne_some_nil (b : UInt8) (bs : Path.Bytes) :
    decodeOne (b :: bs) ≠ some [] := by
  by_cases hb37 : b = 37
  · cases bs with
    | nil => rw [decodeOne.eq_def]; simp [hb37]
    | cons a rest =>
      cases rest with
      | nil => rw [decodeOne.eq_def]; simp [hb37]
      | cons c rest2 =>
        rw [decodeOne.eq_def]; simp only [hb37, ↓reduceIte]
        cases hdec : Path.decode a c
        · simp
        · cases hrest : decodeOne rest2 <;> simp
  · rw [decodeOne.eq_def]; simp only [hb37, ↓reduceIte]
    cases hrest : decodeOne bs <;> simp

private theorem decode_eq_name_range_loop_spec (q : Slice U8) (stop : Usize)
    (target : Slice U8) (t_end : Usize)
    (hstop : stop.val ≤ q.val.length) (htend : t_end.val ≤ target.val.length) :
    ∀ d (i j : Usize), stop.val - i.val = d → i.val ≤ stop.val → j.val ≤ t_end.val →
      ∀ r, transform.decode_eq_name_range_loop q stop target t_end i j = .ok r →
        r = decide (decodeOne (subBytes q i.val stop.val) = some (subBytes target j.val t_end.val)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hd hle htle r hrun
    rw [transform.decode_eq_name_range_loop.eq_def] at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < stop.val := by scalar_tac
      split at hrun
      · rename_i hjge
        have hj : j.val = t_end.val := by scalar_tac
        simp only [Result.ok.injEq] at hrun; subst hrun
        rw [subBytes_empty (s := target) (by omega)]
        have hiltq : i.val < q.val.length := by omega
        have hb : q.val[i.val]? = some q.val[i.val] := List.getElem?_eq_getElem hiltq
        have hne : decodeOne (subBytes q i.val stop.val) ≠ some [] := by
          rw [subBytes_cons hilt hb]
          exact decodeOne_cons_ne_some_nil _ _
        simp [hne]
      · rename_i hjlt
        have hjlt' : j.val < t_end.val := by scalar_tac
        obtain ⟨b, hb, hrun⟩ := bind_inv hrun
        have hget := read_inv hb
        rw [subBytes_cons hilt hget, decodeOne.eq_def]
        split at hrun
        · rename_i hb37
          subst hb37
          have h37 : toByte 37#u8 = 37 := rfl
          simp only [h37, ↓reduceIte]
          obtain ⟨rem, hrem, hrun⟩ := bind_inv hrun
          have hremv : rem.val = stop.val - i.val := (usize_sub_inv hrem).2
          split at hrun
          · rename_i hlt3
            have hrem3 : stop.val - i.val < 3 := by scalar_tac
            simp only [Result.ok.injEq] at hrun; subst hrun
            have hlen : (subBytes q (i.val + 1) stop.val).length < 2 := by
              rw [subBytes_length (by omega) hstop]; omega
            cases hs1 : subBytes q (i.val + 1) stop.val with
            | nil => simp
            | cons a rest1 =>
              cases rest1 with
              | nil => simp
              | cons c rest2 => rw [hs1] at hlen; simp at hlen
          · rename_i hge3
            have hrem3 : 3 ≤ stop.val - i.val := by scalar_tac
            obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
            have hi1v : i1.val = i.val + 1 := next_inv hi1
            obtain ⟨b1, hb1, hrun⟩ := bind_inv hrun
            obtain ⟨o1, ho1, hrun⟩ := bind_inv hrun
            have hget1 : q.val[i.val + 1]? = some b1 := by rw [← hi1v]; exact read_inv hb1
            have hd1 := hex_digit_spec b1 ho1
            have hcons1 : subBytes q (i.val + 1) stop.val = toByte b1 :: subBytes q (i.val + 2) stop.val :=
              subBytes_cons (by omega) hget1
            cases o1 with
            | none =>
              simp only [Result.ok.injEq] at hrun; subst hrun
              rw [hcons1]
              have hne2 : (subBytes q (i.val + 2) stop.val).length > 0 := by
                rw [subBytes_length (by omega) hstop]; omega
              cases hs2 : subBytes q (i.val + 2) stop.val with
              | nil => rw [hs2] at hne2; simp at hne2
              | cons c rest2 =>
                simp [Path.decode, ← hd1]
            | some d1 =>
              obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
              have hi2v : i2.val = i.val + 2 := by
                change UScalar.add i 2#usize = .ok i2 at hi2
                unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hi2
                split at hi2 <;> simp at hi2
                subst i2; rfl
              obtain ⟨b2, hb2, hrun⟩ := bind_inv hrun
              obtain ⟨o2, ho2, hrun⟩ := bind_inv hrun
              have hget2 : q.val[i.val + 2]? = some b2 := by rw [← hi2v]; exact read_inv hb2
              have hd2 := hex_digit_spec b2 ho2
              have hcons2 : subBytes q (i.val + 2) stop.val = toByte b2 :: subBytes q (i.val + 3) stop.val :=
                subBytes_cons (by omega) hget2
              rw [hcons1, hcons2]
              cases o2 with
              | none =>
                simp only [Result.ok.injEq] at hrun; subst hrun
                simp [Path.decode, ← hd1, ← hd2]
              | some d2 =>
                obtain ⟨i3, hi3, hrun⟩ := bind_inv hrun
                have hi3v : i3.val = i.val + 3 := by
                  change UScalar.add i 3#usize = .ok i3 at hi3
                  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hi3
                  split at hi3 <;> simp at hi3
                  subst i3; rfl
                obtain ⟨mul16, hmul16, hrun⟩ := bind_inv hrun
                obtain ⟨byte, hbyte, hrun⟩ := bind_inv hrun
                obtain ⟨tb, htb, hrun⟩ := bind_inv hrun
                have hbyte_val : 16 * d1.val + d2.val = byte.val := by
                  have hm := u8_mul_inv hmul16
                  have ha := u8_add_inv hbyte
                  have h16 : (16#u8).val = 16 := rfl
                  rw [h16] at hm
                  omega
                have hdec : Path.decode (toByte b1) (toByte b2) = some (toByte byte) := by
                  simp only [Path.decode, ← hd1, ← hd2, Option.map_some]
                  change some (UInt8.ofNat (16 * d1.val + d2.val)) = some (toByte byte)
                  congr 1
                  rw [← UInt8.toNat_inj, toByte_toNat, UInt8.toNat_ofNat']
                  have hblt : byte.val < 256 := byte.bv.isLt
                  rw [hbyte_val, Nat.mod_eq_of_lt hblt]
                have htcons := subBytes_cons hjlt' (read_inv htb)
                rw [htcons]
                dsimp only
                simp only [hdec, Bind.bind, Option.bind]
                split at hrun
                · rename_i hne
                  simp only [Result.ok.injEq] at hrun; subst hrun
                  have hne1 : byte ≠ tb := bne_iff_ne.mp hne
                  have hne' : toByte byte ≠ toByte tb := fun he => hne1 (toByte_eq_iff.mp he)
                  cases decodeOne (subBytes q (i.val + 3) stop.val) <;> simp [hne']
                · rename_i heq
                  have heq' : byte = tb := by by_contra hne1; exact heq (bne_iff_ne.mpr hne1)
                  subst heq'
                  obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
                  have hj1v : j1.val = j.val + 1 := next_inv hj1
                  have hrec := ih (stop.val - i3.val) (by omega) i3 j1 rfl (by omega) (by omega) r hrun
                  rw [hrec, hi3v, hj1v]
                  cases decodeOne (subBytes q (i.val + 3) stop.val) <;> simp
        · rename_i hbne37
          have hne37 : toByte b ≠ 37 := fun he => hbne37 (toByte_eq_iff.mp he)
          simp only [hne37, ↓reduceIte]
          obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
          have hi1v : i1.val = i.val + 1 := next_inv hi1
          obtain ⟨tb, htb, hrun⟩ := bind_inv hrun
          have htcons := subBytes_cons hjlt' (read_inv htb)
          rw [htcons]
          split at hrun
          · rename_i hne
            simp only [Result.ok.injEq] at hrun; subst hrun
            have hne1 : b ≠ tb := bne_iff_ne.mp hne
            have hne' : toByte b ≠ toByte tb := fun he => hne1 (toByte_eq_iff.mp he)
            cases decodeOne (subBytes q (i.val + 1) stop.val) <;> simp [hne']
          · rename_i heq
            have heq' : b = tb := by by_contra hne1; exact heq (bne_iff_ne.mpr hne1)
            subst heq'
            obtain ⟨j1, hj1, hrun⟩ := bind_inv hrun
            have hj1v : j1.val = j.val + 1 := next_inv hj1
            have hrec := ih (stop.val - i1.val) (by omega) i1 j1 rfl (by omega) (by omega) r hrun
            rw [hrec, hi1v, hj1v]
            cases decodeOne (subBytes q (i.val + 1) stop.val) <;> simp
    · rename_i hge
      have hi : i.val = stop.val := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      rw [subBytes_empty (by omega)]
      simp only [decodeOne, Option.some.injEq]
      have hiff : [] = subBytes target j.val t_end.val ↔ j = t_end := by
        constructor
        · intro he
          have hlen := subBytes_length (s := target) htle htend
          rw [← he] at hlen; simp at hlen
          exact UScalar.eq_of_val_eq (by omega)
        · intro he; subst he; rw [subBytes_empty (by omega)]
      by_cases hj : j = t_end
      · simp [hj, hiff.mpr hj]
      · have hne : [] ≠ subBytes target j.val t_end.val := fun he => hj (hiff.mp he)
        simp [hj, hne]

private theorem decode_eq_name_range_spec (q : Slice U8) (start stop : Usize)
    (target : Slice U8) (t_start t_end : Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ q.val.length)
    (h3 : t_start.val ≤ t_end.val) (h4 : t_end.val ≤ target.val.length)
    {r : Bool}
    (h : transform.decode_eq_name_range q start stop target t_start t_end = .ok r) :
    r = decide (decodeOne (subBytes q start.val stop.val) = some (subBytes target t_start.val t_end.val)) := by
  unfold transform.decode_eq_name_range at h
  split at h; · exfalso; scalar_tac
  dsimp only at h
  split at h; · exfalso; scalar_tac
  split at h; · exfalso; scalar_tac
  split at h; · exfalso; scalar_tac
  exact decode_eq_name_range_loop_spec q stop target t_end h2 h4
    (stop.val - start.val) start t_start rfl h1 h3 r h

private theorem name_in_packed_loop_spec (q : Slice U8) (start stop : Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ q.val.length)
    (dk : Path.Bytes) (hdk : decodeOne (subBytes q start.val stop.val) = some dk)
    (packed : Slice U8) (n : Usize) (hn : n.val = packed.val.length) :
    ∀ d (pos : Usize), n.val - pos.val = d → pos.val ≤ n.val →
      ∀ r, transform.name_in_packed_loop q start stop packed n pos = .ok r →
        r = (splitAmp (subBytes packed pos.val n.val)).contains dk := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pos hd hle r hrun
    rw [transform.name_in_packed_loop.eq_def] at hrun
    split at hrun
    · rename_i hlt
      have hposlt : pos.val < n.val := by scalar_tac
      obtain ⟨seg_end, hseg, hrun⟩ := bind_inv hrun
      obtain ⟨hs1, hs2, hno, hsep⟩ := find_byte_loop_spec packed n 38#u8 (by omega)
        (n.val - pos.val) pos rfl hle seg_end hseg
      have hstep := splitAmp_subBytes_step hs1 hs2 (by omega) hno hsep
      rw [hstep]
      split at hrun
      · rename_i hgt
        have hgt' : seg_end.val > pos.val := by scalar_tac
        obtain ⟨eqb, heqb, hrun⟩ := bind_inv hrun
        have heqb' := decode_eq_name_range_spec q start stop packed pos seg_end
          h1 h2 hs1 (by omega) heqb
        rw [hdk] at heqb'
        simp only [Option.some.injEq] at heqb'
        simp only [hgt', ↓reduceIte]
        split at hrun
        · rename_i ht
          simp only [Result.ok.injEq] at hrun; subst hrun ht
          have heq : dk = subBytes packed pos.val seg_end.val := of_decide_eq_true heqb'.symm
          simp [heq]
        · rename_i hf
          simp only [Bool.not_eq_true] at hf; subst hf
          have hne : dk ≠ subBytes packed pos.val seg_end.val := of_decide_eq_false heqb'.symm
          have hnot_eq : (dk == subBytes packed pos.val seg_end.val) = false :=
            beq_false_of_ne hne
          split at hrun
          · rename_i hseglt
            have hseglt' : seg_end.val < n.val := by scalar_tac
            obtain ⟨pos1, hpos1, hrun⟩ := bind_inv hrun
            have hpos1v : pos1.val = seg_end.val + 1 := next_inv hpos1
            have hrec := ih (n.val - pos1.val) (by omega) pos1 rfl (by omega) r hrun
            simp [hseglt', hne, hrec, hpos1v]
          · rename_i hsegge
            have hsegeq : seg_end.val = n.val := by scalar_tac
            have hrec := ih (n.val - n.val) (by omega) n rfl (by omega) r hrun
            have hnotlt : ¬(seg_end.val < n.val) := by omega
            simp only [hnotlt, ↓reduceIte, List.append_nil, List.contains_cons, List.contains_nil,
              Bool.or_false, hnot_eq]
            rw [hrec, subBytes_empty (by omega)]; rfl
      · rename_i hle_seg
        have hnotgt : ¬(seg_end.val > pos.val) := by scalar_tac
        have hpeq : seg_end.val = pos.val := by omega
        simp only [hnotgt, ↓reduceIte, List.nil_append]
        split at hrun
        · rename_i hseglt
          have hseglt' : seg_end.val < n.val := by scalar_tac
          obtain ⟨pos1, hpos1, hrun⟩ := bind_inv hrun
          have hpos1v : pos1.val = seg_end.val + 1 := next_inv hpos1
          have hrec := ih (n.val - pos1.val) (by omega) pos1 rfl (by omega) r hrun
          simp [hseglt', hrec, hpos1v]
        · rename_i hsegge
          exfalso; scalar_tac
    · rename_i hge
      have hpeq : pos.val = n.val := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      rw [subBytes_empty (by omega)]; rfl

private theorem name_in_packed_spec (q : Slice U8) (start stop : Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ q.val.length)
    (dk : Path.Bytes) (hdk : decodeOne (subBytes q start.val stop.val) = some dk)
    (packed : Slice U8) {r : Bool}
    (h : transform.name_in_packed q start stop packed = .ok r) :
    r = (splitAmp (toBytes packed.val)).contains dk := by
  unfold transform.name_in_packed at h
  have hloop := name_in_packed_loop_spec q start stop h1 h2 dk hdk packed packed.len
    (by simp [Slice.len]) packed.len.val 0#usize (by simp) (by simp) r h
  simpa [Slice.len, subBytes_full] using hloop

private theorem push_range_loop_spec (s : Slice U8) (stop : Usize) (_hstop : stop.val ≤ s.val.length) :
    ∀ d (out : alloc.vec.Vec U8) (i : Usize),
      stop.val - i.val = d → i.val ≤ stop.val →
      ∀ res, transform.push_range_loop out s stop i = .ok res →
        toBytes res.val = toBytes out.val ++ subBytes s i.val stop.val := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro out i hd hle res hrun
    rw [transform.push_range_loop.eq_def] at hrun
    split at hrun
    · rename_i hlt
      have hilt : i.val < stop.val := by scalar_tac
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      obtain ⟨out1, hout1, hrun⟩ := bind_inv hrun
      obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
      have hi1v : i1.val = i.val + 1 := next_inv hi1
      have hp := vec_push_inv hout1
      have hrec := ih (stop.val - i1.val) (by omega) out1 i1 rfl (by omega) res hrun
      rw [hrec, hp, toBytes_append, hi1v, subBytes_cons hilt (read_inv hb)]
      simp [toBytes, List.append_assoc]
    · rename_i hge
      have hi : i.val = stop.val := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      rw [subBytes_empty (by omega)]; simp

private theorem joinAmp_nonempty_isEmpty :
    ∀ (xs : List Path.Bytes), (∀ x ∈ xs, !x.isEmpty = true) →
      (joinAmp xs).isEmpty = xs.isEmpty := by
  intro xs hne
  cases xs with
  | nil => rfl
  | cons x rest =>
    have hx : x ≠ [] := fun h => by
      have := hne x (by simp); simp [h] at this
    cases rest with
    | nil =>
      cases x with
      | nil => exact absurd rfl hx
      | cons _ _ => rfl
    | cons y ys =>
      cases x with
      | nil => exact absurd rfl hx
      | cons _ _ => rfl

private theorem joinAmp_append_nonempty :
    ∀ (xs : List Path.Bytes) (y : Path.Bytes),
      joinAmp (xs ++ [y]) = if xs.isEmpty then y else joinAmp xs ++ [38] ++ y := by
  intro xs y
  induction xs with
  | nil => simp [joinAmp]
  | cons x rest ih =>
    cases rest with
    | nil => simp [joinAmp]
    | cons z zs =>
      simp only [List.cons_append, joinAmp, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hih := ih
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hih
      rw [← List.cons_append, hih]
      simp [List.append_assoc]

private theorem joinAmp_append_split :
    ∀ (xs ys : List Path.Bytes),
      joinAmp (xs ++ ys) =
        if xs.isEmpty then joinAmp ys
        else if ys.isEmpty then joinAmp xs
        else joinAmp xs ++ [38] ++ joinAmp ys := by
  intro xs ys
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases ys with
    | nil => simp
    | cons y ys' =>
      cases rest with
      | nil => simp [joinAmp]
      | cons z zs =>
        simp only [List.cons_append, joinAmp, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hih := ih
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hih
        rw [← List.cons_append, hih]
        simp [List.append_assoc]

private theorem retain_query_loop_spec (raw_query : Slice U8) (mode : transform.SelectionMode)
    (selected_packed assigned_packed : Slice U8) (n : Usize) (hn : n.val = raw_query.val.length) :
    let sel := toSelection mode (splitAmp (toBytes selected_packed.val))
    let assigned := splitAmp (toBytes assigned_packed.val)
    ∀ d (out : alloc.vec.Vec U8) (acc : List Path.Bytes) (pos : Usize),
      n.val - pos.val = d → pos.val ≤ n.val →
      (∀ x ∈ acc, !x.isEmpty = true) →
      toBytes out.val = joinAmp acc →
      ∀ res, transform.retain_query_loop raw_query mode selected_packed assigned_packed out n pos = .ok res →
        match retainList sel assigned (splitAmp (subBytes raw_query pos.val n.val)) with
        | none => res = .Err .InvalidInput
        | some kept => ∃ v, res = .Ok v ∧ toBytes v.val = joinAmp (acc ++ kept) := by
  intro sel assigned d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro out acc pos hd hle hacc_ne hout res hrun
    rw [transform.retain_query_loop.eq_def] at hrun
    split at hrun
    · rename_i hlt
      have hposlt : pos.val < n.val := by scalar_tac
      obtain ⟨seg_end, hseg, hrun⟩ := bind_inv hrun
      obtain ⟨hs1, hs2, hno_amp, hsep_amp⟩ := find_byte_loop_spec raw_query n 38#u8 (by omega)
        (n.val - pos.val) pos rfl hle seg_end hseg
      have hstep := splitAmp_subBytes_step hs1 hs2 (by omega) hno_amp hsep_amp
      rw [hstep]
      split at hrun
      · rename_i hgt
        have hgt' : seg_end.val > pos.val := by scalar_tac
        obtain ⟨name_end, hne_find, hrun⟩ := bind_inv hrun
        obtain ⟨hn1, hn2, hno_eq, hsep_eq⟩ := find_byte_loop_spec raw_query seg_end 61#u8 (by omega)
          (seg_end.val - pos.val) pos rfl hs1 name_end hne_find
        have hfn := fieldName_eq_of_find_61 hn1 hn2 hno_eq hsep_eq
        obtain ⟨okn, hokn, hrun⟩ := bind_inv hrun
        have hokn' := validate_raw_name_range_spec raw_query pos name_end hn1 (by omega) hokn
        have hseg_ne : !(subBytes raw_query pos.val seg_end.val).isEmpty = true := by
          have hlen := subBytes_length (s := raw_query) hs1 (by omega)
          cases hs : subBytes raw_query pos.val seg_end.val with
          | nil => rw [hs] at hlen; simp at hlen; omega
          | cons _ _ => rfl
        -- Compute tail split
        let tailSegs := if seg_end.val < n.val then splitAmp (subBytes raw_query (seg_end.val + 1) n.val) else []
        have hcons_segs :
            (if seg_end.val > pos.val then [subBytes raw_query pos.val seg_end.val] else []) ++ tailSegs =
              subBytes raw_query pos.val seg_end.val :: tailSegs := by
          simp [hgt']
        change match retainList sel assigned
            ((if seg_end.val > pos.val then [subBytes raw_query pos.val seg_end.val] else []) ++ tailSegs) with
          | none => res = .Err .InvalidInput
          | some kept => ∃ v, res = .Ok v ∧ toBytes v.val = joinAmp (acc ++ kept)
        rw [hcons_segs]
        unfold retainList
        rw [hfn]
        dsimp only
        cases okn with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hrun; subst hrun
          cases hemp : (subBytes raw_query pos.val name_end.val).isEmpty with
          | true => rfl
          | false =>
            rw [hemp] at hokn'
            simp only [Bool.not_false, Bool.true_and] at hokn'
            cases hdec : decodeOne (subBytes raw_query pos.val name_end.val) with
            | none => rfl
            | some _ => rw [hdec] at hokn'; cases hokn'
        | true =>
          simp only [↓reduceIte] at hrun
          have ⟨hname_ne, hdec_some⟩ :
              (subBytes raw_query pos.val name_end.val).isEmpty = false ∧
              (decodeOne (subBytes raw_query pos.val name_end.val)).isSome = true := by
            have h1 := Bool.and_eq_true_iff.mp hokn'.symm
            refine ⟨?_, h1.2⟩
            cases hb : (subBytes raw_query pos.val name_end.val).isEmpty with
            | false => rfl
            | true => rw [hb] at h1; cases h1.1
          obtain ⟨dk, hdk⟩ := Option.isSome_iff_exists.mp hdec_some
          simp only [hname_ne, Bool.false_eq_true, ↓reduceIte, hdk]
          dsimp only [Bind.bind, Option.bind]
          obtain ⟨in_sel, hin_sel, hrun⟩ := bind_inv hrun
          obtain ⟨keep, hkeep, hrun⟩ := bind_inv hrun
          obtain ⟨out1, hout1, hrun⟩ := bind_inv hrun
          have hin_sel_eq : in_sel = sel.selects dk := by
            cases mode with
            | All =>
              simp only [Result.ok.injEq] at hin_sel; subst hin_sel; rfl
            | Only =>
              exact name_in_packed_spec raw_query pos name_end hn1 (by omega) dk hdk selected_packed hin_sel
            | Except =>
              obtain ⟨b1, hb1, hin_sel⟩ := bind_inv hin_sel
              simp only [Result.ok.injEq] at hin_sel; subst hin_sel
              have hb1' := name_in_packed_spec raw_query pos name_end hn1 (by omega) dk hdk selected_packed hb1
              simp [sel, toSelection, Selection.selects, hb1']
          have hkeep_eq : keep = (sel.selects dk && !assigned.contains dk) := by
            rw [← hin_sel_eq]
            cases in_sel with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hkeep; subst hkeep; rfl
            | true =>
              simp only [↓reduceIte] at hkeep
              obtain ⟨b1, hb1, hkeep⟩ := bind_inv hkeep
              simp only [Result.ok.injEq] at hkeep; subst hkeep
              have hb1' := name_in_packed_spec raw_query pos name_end hn1 (by omega) dk hdk assigned_packed hb1
              simp [assigned, hb1']
          let acc1 := if keep then acc ++ [subBytes raw_query pos.val seg_end.val] else acc
          have hacc1_ne : ∀ x ∈ acc1, !x.isEmpty = true := by
            intro x hx
            dsimp only [acc1] at hx
            cases keep with
            | false => exact hacc_ne x hx
            | true =>
              simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hacc_ne x hx
              · exact hseg_ne
          have hout1_eq : toBytes out1.val = joinAmp acc1 := by
            dsimp only [acc1]
            cases keep with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hout1 ⊢
              subst hout1; exact hout
            | true =>
              simp only [↓reduceIte] at hout1 ⊢
              obtain ⟨bemp, hbemp, hout1⟩ := bind_inv hout1
              obtain ⟨out2, hout2, hout1⟩ := bind_inv hout1
              have hbemp' := vec_is_empty_inv hbemp
              have hacc_emp : bemp = acc.isEmpty := by
                rw [hbemp', ← joinAmp_nonempty_isEmpty acc hacc_ne, ← hout]
                cases out.val <;> rfl
              have hpr := push_range_loop_spec raw_query seg_end (by omega)
                (seg_end.val - pos.val) out2 pos rfl hs1 out1 hout1
              rw [hpr, joinAmp_append_nonempty]
              cases hbe : bemp with
              | true =>
                rw [hbe] at hout2
                simp only [↓reduceIte, Result.ok.injEq] at hout2; subst hout2
                have hacc_e : acc.isEmpty = true := by rw [← hacc_emp, hbe]
                have hacc_nil : acc = [] := List.isEmpty_iff.mp hacc_e
                rw [hout, hacc_nil]; rfl
              | false =>
                rw [hbe] at hout2
                simp only [Bool.false_eq_true, ↓reduceIte] at hout2
                have hp := vec_push_inv hout2
                have hacc_e : acc.isEmpty = false := by rw [← hacc_emp, hbe]
                rw [hp, toBytes_append, hout]
                simp only [hacc_e, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
                rfl
          -- Recurse on remaining segments
          have hrec_res :
              match retainList sel assigned tailSegs with
              | none => res = .Err .InvalidInput
              | some kept => ∃ v, res = .Ok v ∧ toBytes v.val = joinAmp (acc1 ++ kept) := by
            dsimp only [tailSegs]
            split at hrun
            · rename_i hseglt
              have hseglt' : seg_end.val < n.val := by exact hseglt
              obtain ⟨pos1, hpos1, hrun⟩ := bind_inv hrun
              have hpos1v : pos1.val = seg_end.val + 1 := next_inv hpos1
              have hrec := ih (n.val - pos1.val) (by omega) out1 acc1 pos1 rfl (by omega)
                hacc1_ne hout1_eq res hrun
              rw [hpos1v] at hrec
              simp only [hseglt', ↓reduceIte]
              exact hrec
            · rename_i hsegge
              have hnotlt : ¬(seg_end.val < n.val) := by exact hsegge
              have hrec := ih (n.val - n.val) (by omega) out1 acc1 n rfl (by omega)
                hacc1_ne hout1_eq res hrun
              simp only [hnotlt, ↓reduceIte]
              rw [subBytes_empty (Nat.le_refl _)] at hrec
              exact hrec
          cases htail : retainList sel assigned tailSegs with
          | none =>
            rw [htail] at hrec_res
            exact hrec_res
          | some tail =>
            rw [htail] at hrec_res
            rw [← hkeep_eq]
            dsimp only [acc1] at hrec_res
            cases keep with
            | true =>
              simp only [↓reduceIte] at hrec_res ⊢
              simpa only [List.append_assoc, List.singleton_append] using hrec_res
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hrec_res ⊢
              exact hrec_res
      · rename_i hle_seg
        have hnotgt : ¬(seg_end.val > pos.val) := by scalar_tac
        have hpeq : seg_end.val = pos.val := by omega
        simp only [hnotgt, ↓reduceIte, List.nil_append]
        split at hrun
        · rename_i hseglt
          have hseglt' : seg_end.val < n.val := by scalar_tac
          obtain ⟨pos1, hpos1, hrun⟩ := bind_inv hrun
          have hpos1v : pos1.val = seg_end.val + 1 := next_inv hpos1
          have hrec := ih (n.val - pos1.val) (by omega) out acc pos1 rfl (by omega)
            hacc_ne hout res hrun
          simpa [hseglt', hpos1v] using hrec
        · rename_i hsegge
          exfalso; scalar_tac
    · rename_i hge
      have hpeq : pos.val = n.val := by scalar_tac
      simp only [Result.ok.injEq] at hrun; subst hrun
      rw [subBytes_empty (by omega)]
      refine ⟨out, rfl, ?_⟩
      simpa [splitAmp, retainList] using hout

/-- Extracted `transform::retain_query` agrees identically with `Spec.Transform.retainFields`
    joined by `&`. -/
theorem retain_query_eq (raw_query : Slice U8) (mode : transform.SelectionMode)
    (selected_packed assigned_packed : Slice U8)
    {res : core.result.Result (alloc.vec.Vec U8) transform.TargetError}
    (h : transform.retain_query raw_query mode selected_packed assigned_packed = .ok res) :
    let sel := toSelection mode (splitAmp (toBytes selected_packed.val))
    let assigned := splitAmp (toBytes assigned_packed.val)
    match retainFields sel assigned (toBytes raw_query.val) with
    | none => res = .Err .InvalidInput
    | some kept => ∃ v, res = .Ok v ∧ toBytes v.val = joinAmp kept := by
  unfold transform.retain_query at h
  have hloop := retain_query_loop_spec raw_query mode selected_packed assigned_packed
    raw_query.len (by simp [Slice.len]) raw_query.len.val (alloc.vec.Vec.new U8) [] 0#usize
    (by simp) (by simp) (by simp) (by simp [alloc.vec.Vec.new, toBytes, joinAmp]) res h
  simpa [retainFields, Slice.len, subBytes_full] using hloop

/-! ## 6. Bounded Target Length & Target Assembly (`checked_target_len`, `assemble_target`) -/

private theorem checked_add_bounded_spec (a b max : Usize) {res : Option Usize}
    (h : transform.checked_add_bounded a b max = .ok res) :
    res.map UScalar.val = if a.val + b.val ≤ max.val then some (a.val + b.val) else none := by
  unfold transform.checked_add_bounded at h
  split at h
  · rename_i hgt
    simp only [Result.ok.injEq] at h; subst h
    have : ¬(a.val + b.val ≤ max.val) := by scalar_tac
    simp [this]
  · rename_i hle
    obtain ⟨rem, hrem, h⟩ := bind_inv h
    have hremv : rem.val = max.val - a.val := (usize_sub_inv hrem).2
    split at h
    · rename_i hbgt
      simp only [Result.ok.injEq] at h; subst h
      have : ¬(a.val + b.val ≤ max.val) := by scalar_tac
      simp [this]
    · rename_i hble
      obtain ⟨sum, hsum, h⟩ := bind_inv h
      simp only [Result.ok.injEq] at h; subst h
      have hsumv : sum.val = a.val + b.val := by
        change UScalar.add a b = .ok sum at hsum
        unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hsum
        split at hsum <;> simp at hsum
        subst sum; rfl
      have hok : a.val + b.val ≤ max.val := by scalar_tac
      simp [hok, hsumv]

/-- Extracted `transform::checked_target_len` returns `some n` iff
    `Spec.Transform.targetLen path_len retained_len suffix_len ≤ max_len`, without overflow. -/
theorem checked_target_len_iff (path_len retained_len suffix_len max_len : Usize)
    {res : Option Usize}
    (h : transform.checked_target_len path_len retained_len suffix_len max_len = .ok res) :
    res.map UScalar.val =
      if targetLen path_len.val retained_len.val suffix_len.val ≤ max_len.val then
        some (targetLen path_len.val retained_len.val suffix_len.val)
      else none := by
  unfold transform.checked_target_len at h
  obtain ⟨q_sep, hq, h⟩ := bind_inv h
  obtain ⟨amp_sep, hamp, h⟩ := bind_inv h
  have hqv : q_sep.val = if (retained_len.val > 0 || suffix_len.val > 0) then 1 else 0 := by
    split at hq
    · rename_i hr0
      have hr0' : retained_len.val = 0 := by have := congrArg UScalar.val hr0; simpa using this
      split at hq
      · rename_i hs0
        have hs0' : suffix_len.val = 0 := by have := congrArg UScalar.val hs0; simpa using this
        simp only [Result.ok.injEq] at hq; subst hq
        simp [hr0', hs0']
      · rename_i hsnz
        have hsnz' : suffix_len.val > 0 := by
          have : suffix_len.val ≠ 0 := fun h0 => hsnz (UScalar.eq_of_val_eq h0)
          omega
        simp only [Result.ok.injEq] at hq; subst hq
        simp [hr0', hsnz']
    · rename_i hrnz
      have hrnz' : retained_len.val > 0 := by
        have : retained_len.val ≠ 0 := fun h0 => hrnz (UScalar.eq_of_val_eq h0)
        omega
      simp only [Result.ok.injEq] at hq; subst hq
      simp [hrnz']
  have hampv : amp_sep.val = if (retained_len.val > 0 && suffix_len.val > 0) then 1 else 0 := by
    split at hamp
    · rename_i hrpos
      have hrpos' : retained_len.val > 0 := by scalar_tac
      split at hamp
      · rename_i hspos
        have hspos' : suffix_len.val > 0 := by scalar_tac
        simp only [Result.ok.injEq] at hamp; subst hamp
        simp [hrpos', hspos']
      · rename_i hs0
        have hs0' : ¬(suffix_len.val > 0) := by scalar_tac
        simp only [Result.ok.injEq] at hamp; subst hamp
        simp [hrpos', hs0']
    · rename_i hr0
      have hr0' : ¬(retained_len.val > 0) := by scalar_tac
      simp only [Result.ok.injEq] at hamp; subst hamp
      simp [hr0']
  have htlen : targetLen path_len.val retained_len.val suffix_len.val =
      path_len.val + q_sep.val + retained_len.val + amp_sep.val + suffix_len.val := by
    unfold targetLen; rw [hqv, hampv]
  rw [htlen]
  obtain ⟨o0, ho0, h⟩ := bind_inv h
  have hs0 := checked_add_bounded_spec path_len q_sep max_len ho0
  cases o0 with
  | none =>
    simp only [Result.ok.injEq] at h; subst h
    simp only [Option.map_none] at hs0
    have hgt : ¬(path_len.val + q_sep.val ≤ max_len.val) := by
      by_contra hle; simp [hle] at hs0
    have : ¬(path_len.val + q_sep.val + retained_len.val + amp_sep.val + suffix_len.val ≤ max_len.val) := by omega
    simp [this]
  | some v0 =>
    simp only [Option.map_some] at hs0
    have ⟨hv0_le, hv0_eq⟩ : path_len.val + q_sep.val ≤ max_len.val ∧ v0.val = path_len.val + q_sep.val := by
      split at hs0
      · rename_i hle; exact ⟨hle, Option.some.inj hs0⟩
      · cases hs0
    obtain ⟨o1, ho1, h⟩ := bind_inv h
    have hs1 := checked_add_bounded_spec v0 retained_len max_len ho1
    cases o1 with
    | none =>
      simp only [Result.ok.injEq] at h; subst h
      simp only [Option.map_none] at hs1
      have hgt : ¬(v0.val + retained_len.val ≤ max_len.val) := by
        by_contra hle; simp [hle] at hs1
      have : ¬(path_len.val + q_sep.val + retained_len.val + amp_sep.val + suffix_len.val ≤ max_len.val) := by omega
      simp [this]
    | some v1 =>
      simp only [Option.map_some] at hs1
      have ⟨hv1_le, hv1_eq⟩ : v0.val + retained_len.val ≤ max_len.val ∧ v1.val = v0.val + retained_len.val := by
        split at hs1
        · rename_i hle; exact ⟨hle, Option.some.inj hs1⟩
        · cases hs1
      obtain ⟨o2, ho2, h⟩ := bind_inv h
      have hs2 := checked_add_bounded_spec v1 amp_sep max_len ho2
      cases o2 with
      | none =>
        simp only [Result.ok.injEq] at h; subst h
        simp only [Option.map_none] at hs2
        have hgt : ¬(v1.val + amp_sep.val ≤ max_len.val) := by
          by_contra hle; simp [hle] at hs2
        have : ¬(path_len.val + q_sep.val + retained_len.val + amp_sep.val + suffix_len.val ≤ max_len.val) := by omega
        simp [this]
      | some v2 =>
        simp only [Option.map_some] at hs2
        have ⟨hv2_le, hv2_eq⟩ : v1.val + amp_sep.val ≤ max_len.val ∧ v2.val = v1.val + amp_sep.val := by
          split at hs2
          · rename_i hle; exact ⟨hle, Option.some.inj hs2⟩
          · cases hs2
        have hs3 := checked_add_bounded_spec v2 suffix_len max_len h
        have hv2_full : v2.val = path_len.val + q_sep.val + retained_len.val + amp_sep.val := by omega
        simpa [hv2_full] using hs3

/-- Combined query bytes produced by joining `retained` and `suffix`. -/
def combinedQuery (retained suffix : Path.Bytes) : Option Path.Bytes :=
  if retained.isEmpty && suffix.isEmpty then
    none
  else if retained.isEmpty then
    some suffix
  else if suffix.isEmpty then
    some retained
  else
    some (retained ++ [38] ++ suffix)

theorem combinedQuery_eq_joinAmp {kept encoded : List Path.Bytes}
    (hk : ∀ x ∈ kept, !x.isEmpty = true)
    (he : ∀ x ∈ encoded, !x.isEmpty = true) :
    combinedQuery (joinAmp kept) (joinAmp encoded) =
      let out := joinAmp (kept ++ encoded)
      if out.isEmpty then none else some out := by
  unfold combinedQuery
  rw [joinAmp_append_split, joinAmp_nonempty_isEmpty kept hk, joinAmp_nonempty_isEmpty encoded he]
  cases hk_e : kept.isEmpty <;> cases he_e : encoded.isEmpty
  · have h1 : (joinAmp kept ++ [38] ++ joinAmp encoded).isEmpty = false := by
      cases kept with
      | nil => simp at hk_e
      | cons x xs =>
        have hx : x ≠ [] := fun h => by have := hk x (by simp); simp [h] at this
        cases x with
        | nil => exact absurd rfl hx
        | cons _ _ => cases xs <;> rfl
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, h1]
  · have h1 : (joinAmp kept).isEmpty = false := by
      rw [joinAmp_nonempty_isEmpty kept hk]; exact hk_e
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, h1]
  · have h1 : (joinAmp encoded).isEmpty = false := by
      rw [joinAmp_nonempty_isEmpty encoded he]; exact he_e
    simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, h1]
  · have he_nil : encoded = [] := List.isEmpty_iff.mp he_e
    simp [he_nil, joinAmp]

private def targetBytes (path : Path.Bytes) (q : Option Path.Bytes) : Path.Bytes :=
  match q with
  | none => path
  | some q => path ++ [63] ++ q

private theorem assembleTarget_true_eq (path : Path.Bytes) (q : Option Path.Bytes) :
    Spec.Transform.assembleTarget path q true =
      if (targetBytes path q).length > maxTargetBytes then none else some (targetBytes path q) := by
  unfold Spec.Transform.assembleTarget targetBytes
  cases q <;> simp

/-- Extracted `transform::assemble_target` agrees identically with `Spec.Transform.assembleTarget`
    when `max_len.val = maxTargetBytes` (`16384`). -/
theorem assemble_target_eq (path retained suffix : Slice U8) (max_len : Usize)
    (hmax : max_len.val = maxTargetBytes)
    {res : core.result.Result (alloc.vec.Vec U8) transform.TargetError}
    (h : transform.assemble_target path retained suffix max_len = .ok res) :
    let q := combinedQuery (toBytes retained.val) (toBytes suffix.val)
    match Spec.Transform.assembleTarget (toBytes path.val) q true with
    | none => res = .Err .TooLong
    | some out => ∃ v, res = .Ok v ∧ toBytes v.val = out := by
  unfold transform.assemble_target at h
  obtain ⟨olen, holen, h⟩ := bind_inv h
  have hlen_spec := checked_target_len_iff path.len retained.len suffix.len max_len holen
  have hcomb_len :
      (targetBytes (toBytes path.val) (combinedQuery (toBytes retained.val) (toBytes suffix.val))).length =
      targetLen path.len.val retained.len.val suffix.len.val := by
    unfold targetBytes combinedQuery targetLen
    cases hr : retained.val <;> cases hs : suffix.val <;>
      simp [Slice.len, hr, hs, toBytes] <;> omega
  dsimp only at h ⊢
  rw [assembleTarget_true_eq, hcomb_len]
  split at h
  · rename_i hnone
    simp only [Result.ok.injEq] at h; subst h
    have ho : olen = none := by
      unfold core.option.Option.is_none at hnone
      cases olen <;> simp_all
    subst ho
    simp only [Option.map_none] at hlen_spec
    have hgt : targetLen path.len.val retained.len.val suffix.len.val > maxTargetBytes := by
      split at hlen_spec
      · cases hlen_spec
      · rename_i hnot; omega
    simp only [hgt, ↓reduceIte]
  · rename_i hsome
    obtain ⟨vlen, hvlen⟩ : ∃ vlen, olen = some vlen := by
      unfold core.option.Option.is_none at hsome
      cases olen with
      | none => simp at hsome
      | some vlen => exact ⟨vlen, rfl⟩
    subst hvlen
    simp only [Option.map_some] at hlen_spec
    have hle : targetLen path.len.val retained.len.val suffix.len.val ≤ maxTargetBytes := by
      split at hlen_spec
      · rename_i hok; omega
      · cases hlen_spec
    have hnotgt : ¬(targetLen path.len.val retained.len.val suffix.len.val > maxTargetBytes) := by omega
    simp only [hnotgt, ↓reduceIte]
    obtain ⟨out0, hout0, h⟩ := bind_inv h
    obtain ⟨ret_emp, hret_emp, h⟩ := bind_inv h
    obtain ⟨suf_emp, hsuf_emp, h⟩ := bind_inv h
    have hout0_eq : toBytes out0.val = toBytes path.val := by
      have hp := push_range_loop_spec path path.len (by simp [Slice.len])
        path.len.val (alloc.vec.Vec.new U8) 0#usize (by simp) (by simp) out0 hout0
      simpa [alloc.vec.Vec.new, toBytes, Slice.len, subBytes_full] using hp
    have hre : ret_emp = (toBytes retained.val).isEmpty := by
      rw [slice_is_empty_inv hret_emp]; cases retained.val <;> rfl
    have hse : suf_emp = (toBytes suffix.val).isEmpty := by
      rw [slice_is_empty_inv hsuf_emp]; cases suffix.val <;> rfl
    have h63 : toByte 63#u8 = 63 := rfl
    have h38 : toByte 38#u8 = 38 := rfl
    have hret_full : subBytes retained (0#usize).val retained.len.val = toBytes retained.val := by
      simpa [Slice.len] using subBytes_full retained
    have hsuf_full : subBytes suffix (0#usize).val suffix.len.val = toBytes suffix.val := by
      simpa [Slice.len] using subBytes_full suffix
    cases ret_emp with
    | true =>
      simp only [↓reduceIte] at h
      cases suf_emp with
      | true =>
        simp only [↓reduceIte, Result.ok.injEq] at h; subst h
        refine ⟨out0, rfl, ?_⟩
        unfold targetBytes combinedQuery
        rw [← hre, ← hse]
        simpa using hout0_eq
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨out1, hout1, h⟩ := bind_inv h
        obtain ⟨out2, hout2, h⟩ := bind_inv h
        obtain ⟨out3, hout3, h⟩ := bind_inv h
        obtain ⟨out4, hout4, h⟩ := bind_inv h
        simp only [Result.ok.injEq] at h; subst h
        simp only [Result.ok.injEq] at hout3; subst hout3
        have hp1 := vec_push_inv hout1
        have hp2 := push_range_loop_spec retained retained.len (by simp [Slice.len])
          retained.len.val out1 0#usize (by simp) (by simp) out2 hout2
        have hp4 := push_range_loop_spec suffix suffix.len (by simp [Slice.len])
          suffix.len.val out2 0#usize (by simp) (by simp) out4 hout4
        have hrnil : toBytes retained.val = [] := List.isEmpty_iff.mp hre.symm
        refine ⟨out4, rfl, ?_⟩
        unfold targetBytes combinedQuery
        rw [← hre, ← hse]
        simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        rw [hp4, hp2, hp1, toBytes_append, hout0_eq, hret_full, hsuf_full, hrnil]
        simp only [List.append_nil, List.append_assoc, toBytes, List.map_cons, List.map_nil, h63]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨out1, hout1, h⟩ := bind_inv h
      obtain ⟨out2, hout2, h⟩ := bind_inv h
      obtain ⟨out3, hout3, h⟩ := bind_inv h
      obtain ⟨out4, hout4, h⟩ := bind_inv h
      simp only [Result.ok.injEq] at h; subst h
      have hp1 := vec_push_inv hout1
      have hp2 := push_range_loop_spec retained retained.len (by simp [Slice.len])
        retained.len.val out1 0#usize (by simp) (by simp) out2 hout2
      have hp4 := push_range_loop_spec suffix suffix.len (by simp [Slice.len])
        suffix.len.val out3 0#usize (by simp) (by simp) out4 hout4
      refine ⟨out4, rfl, ?_⟩
      unfold targetBytes combinedQuery
      rw [← hre, ← hse]
      cases suf_emp with
      | true =>
        simp only [↓reduceIte, Result.ok.injEq] at hout3; subst hout3
        have hsnil : toBytes suffix.val = [] := List.isEmpty_iff.mp hse.symm
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hp4, hp2, hp1, toBytes_append, hout0_eq, hret_full, hsuf_full, hsnil]
        simp only [List.append_nil, List.append_assoc, toBytes, List.map_cons, List.map_nil, h63]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hout3
        have hp3 := vec_push_inv hout3
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hp4, hp3, toBytes_append, hp2, hp1, toBytes_append, hout0_eq, hret_full, hsuf_full]
        simp only [List.append_assoc, toBytes, List.map_cons, List.map_nil, h63, h38]

end GateStudy.TransformProof

#print axioms GateStudy.TransformProof.classify_header_eq
#print axioms GateStudy.TransformProof.valid_header_value_eq
#print axioms GateStudy.TransformProof.valid_header_prefix_eq
#print axioms GateStudy.TransformProof.validate_credential_len_eq
#print axioms GateStudy.TransformProof.percent_encode_component_eq
#print axioms GateStudy.TransformProof.retain_query_eq
#print axioms GateStudy.TransformProof.checked_target_len_iff
#print axioms GateStudy.TransformProof.assemble_target_eq
