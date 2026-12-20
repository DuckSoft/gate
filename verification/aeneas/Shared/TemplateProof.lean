import Loops
import Interpolate
import Contract.Template

/-!
# Aeneas Proof for Production Template Interpolation (`gate-codegen/src/interpolate.rs`)

Connects the Aeneas-extracted `interpolate.parse` to the independent mathematical
specification `Contract.Template.parseBytes`, proving exact agreement of both
merged literal/group pieces and deduplicated capture group slots.
-/

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.Contract.Template
namespace GateStudy.TemplateProof

def toByte (b : Std.U8) : UInt8 := UInt8.ofNat b.val

theorem toByte_toNat (b : Std.U8) : (toByte b).toNat = b.val := by
  simp only [toByte]
  exact Nat.mod_eq_of_lt b.hBounds

theorem toByte_eq_iff (a b : Std.U8) : toByte a = toByte b ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg UInt8.toNat h
    rw [toByte_toNat, toByte_toNat] at hv
    exact UScalar.eq_of_val_eq hv
  · intro h; subst h; rfl

def sliceBytes (s : Slice Std.U8) : List UInt8 :=
  s.val.map toByte

def sliceRange (s : Slice Std.U8) (lo hi : Nat) : List UInt8 :=
  ((s.val.drop lo).take (hi - lo)).map toByte

def decodeSpan (name_bytes : Slice Std.U8) : Option (Std.Usize × Std.Usize) → Option (List UInt8)
  | none => none
  | some (ns, ne) => some (sliceRange name_bytes ns.val ne.val)

def SpansValid (name_bytes : Slice Std.U8) (name_spans : Slice (Option (Std.Usize × Std.Usize))) : Prop :=
  ∀ ns ne, some (ns, ne) ∈ name_spans.val → ns.val ≤ ne.val ∧ ne.val ≤ name_bytes.val.length

def decodeNames (name_bytes : Slice Std.U8) (name_spans : Slice (Option (Std.Usize × Std.Usize))) :
    List (Option (List UInt8)) :=
  name_spans.val.map (decodeSpan name_bytes)

def decodePiece : interpolate.RawPiece → Contract.Template.RawPiece
  | .Text v => .text (v.val.map toByte)
  | .Group s => .group s.val

def decodeTemplate (t : interpolate.RawTemplate) : Contract.Template.RawTemplate :=
  ⟨t.pieces.val.map decodePiece, t.groups.val.map UScalar.val⟩

/-! ## 1. Character Classifiers -/

private theorem is_digit_ok (b : Std.U8) :
    interpolate.is_digit b = .ok (isDigit (toByte b)) := by
  unfold interpolate.is_digit isDigit
  have hv := toByte_toNat b
  by_cases h1 : 48 ≤ b.val
  · by_cases h2 : b.val ≤ 57
    · have ha : (48#u8 : Std.U8) ≤ b := by simpa using h1
      have hb : b ≤ (57#u8 : Std.U8) := by simpa using h2
      have h1' : (48 : UInt8) ≤ toByte b := by rw [UInt8.le_iff_toNat_le, hv]; exact h1
      have h2' : toByte b ≤ (57 : UInt8) := by rw [UInt8.le_iff_toNat_le, hv]; exact h2
      simp [ha, hb, h1', h2']
    · have ha : (48#u8 : Std.U8) ≤ b := by simpa using h1
      have hb : ¬ b ≤ (57#u8 : Std.U8) := by simpa using h2
      have h2' : ¬ toByte b ≤ (57 : UInt8) := by rw [UInt8.le_iff_toNat_le, hv]; exact h2
      simp [ha, hb, h2']
  · have ha : ¬ (48#u8 : Std.U8) ≤ b := by simpa using h1
    have h1' : ¬ (48 : UInt8) ≤ toByte b := by rw [UInt8.le_iff_toNat_le, hv]; exact h1
    simp [ha, h1']

private theorem is_cap_letter_ok (b : Std.U8) :
    interpolate.is_cap_letter b = .ok (isCapLetter (toByte b)) := by
  unfold interpolate.is_cap_letter isCapLetter
  rw [is_digit_ok, bind_ok]
  have hv := toByte_toNat b
  cases isDigit (toByte b) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    have ha : ((97 : UInt8) ≤ toByte b) ↔ 97 ≤ b.val := by rw [UInt8.le_iff_toNat_le, hv]; rfl
    have hz : (toByte b ≤ (122 : UInt8)) ↔ b.val ≤ 122 := by rw [UInt8.le_iff_toNat_le, hv]; rfl
    have hA : ((65 : UInt8) ≤ toByte b) ↔ 65 ≤ b.val := by rw [UInt8.le_iff_toNat_le, hv]; rfl
    have hZ : (toByte b ≤ (90 : UInt8)) ↔ b.val ≤ 90 := by rw [UInt8.le_iff_toNat_le, hv]; rfl
    have h95 : (toByte b == (95 : UInt8)) = decide (b = 95#u8) := by
      by_cases h : b = 95#u8
      · subst h; rfl
      · have hne : toByte b ≠ (95 : UInt8) := fun e => h ((toByte_eq_iff b 95#u8).mp e)
        simp [h, hne]
    rw [h95]
    simp only [ha, hz, hA, hZ]
    change (if 97 ≤ b.val then if b.val ≤ 122 then Result.ok true else if 65 ≤ b.val then if b.val ≤ 90 then Result.ok true else Result.ok (decide (b = 95#u8)) else Result.ok (decide (b = 95#u8))
            else if 65 ≤ b.val then if b.val ≤ 90 then Result.ok true else Result.ok (decide (b = 95#u8)) else Result.ok (decide (b = 95#u8))) = _
    by_cases c1 : 97 ≤ b.val <;> by_cases c2 : b.val ≤ 122 <;>
    by_cases c3 : 65 ≤ b.val <;> by_cases c4 : b.val ≤ 90 <;>
    simp [c1, c2, c3, c4]

/-! ## 2. Reference Scanners (`scan_cap_end`, `scan_close_brace`, `find_ref`) -/

private theorem drop_sliceBytes (s : Slice Std.U8) (k : Nat) :
    (sliceBytes s).drop k = (s.val.drop k).map toByte := by
  simp [sliceBytes, List.map_drop]

private theorem sliceRange_cons {s : Slice Std.U8} {k e : Nat} {b : Std.U8}
    (hk : s.val[k]? = some b) (hle : k < e) :
    sliceRange s k e = toByte b :: sliceRange s (k + 1) e := by
  unfold sliceRange
  have hlt : k < s.val.length := (List.getElem?_eq_some_iff.mp hk).1
  have hdrop : s.val.drop k = b :: s.val.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    have hb : s.val[k] = b := by simpa [List.getElem?_eq_getElem hlt] using hk
    rw [hb]
  have hsub : e - k = (e - (k + 1)) + 1 := by omega
  rw [hdrop, hsub, List.take_succ_cons, List.map_cons]

private theorem sliceRange_empty (s : Slice Std.U8) (k : Nat) :
    sliceRange s k k = [] := by
  simp [sliceRange]

private theorem scan_cap_end_loop_ok (bytes : Slice Std.U8) (k e : Std.Usize)
    (hkle : k.val ≤ bytes.val.length)
    (xs : List Std.U8) (htail : bytes.val.drop k.val = xs)
    (hcall : interpolate.scan_cap_end_loop bytes k = .ok e) :
    k.val ≤ e.val ∧ e.val ≤ bytes.val.length ∧
    sliceRange bytes k.val e.val = (xs.map toByte).takeWhile isCapLetter ∧
    (sliceBytes bytes).drop e.val = (xs.map toByte).dropWhile isCapLetter := by
  induction xs generalizing k with
  | nil =>
    have hge : ¬ k < bytes.len := by
      have := List.drop_eq_nil_iff.mp htail; simp; omega
    rw [interpolate.scan_cap_end_loop.eq_def] at hcall
    simp only [hge, ↓reduceIte, Result.ok.injEq] at hcall
    subst hcall
    refine ⟨Nat.le_refl _, hkle, ?_, ?_⟩
    · simp [sliceRange]
    · simp [drop_sliceBytes, htail]
  | cons b rest ih =>
    obtain ⟨hlt, hat, k1, hadd, hrest⟩ := slice_step htail
    have hk1 : k1.val = k.val + 1 := next_inv hadd
    have hlen : k.val < bytes.val.length := by simpa using hlt
    rw [interpolate.scan_cap_end_loop.eq_def] at hcall
    simp only [hlt, ↓reduceIte, hat, bind_ok, is_cap_letter_ok] at hcall
    cases hcap : isCapLetter (toByte b) with
    | false =>
      simp only [hcap, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hcall
      subst hcall
      refine ⟨Nat.le_refl _, Nat.le_of_lt hlen, ?_, ?_⟩
      · simp [sliceRange, hcap]
      · simp [drop_sliceBytes, htail, hcap]
    | true =>
      simp only [hcap, ↓reduceIte, hadd, bind_ok] at hcall
      obtain ⟨hle1, hbd, hrg, hdp⟩ := ih k1 (by omega) hrest hcall
      have hat' : bytes.val[k.val]? = some b := read_inv hat
      refine ⟨by omega, hbd, ?_, ?_⟩
      · rw [sliceRange_cons hat' (by omega), ← hk1, hrg]
        simp [hcap]
      · simpa [hcap] using hdp

private theorem scan_close_brace_loop_ok (bytes : Slice Std.U8) (k : Std.Usize)
    (xs : List Std.U8) (htail : bytes.val.drop k.val = xs)
    (res : Option Std.Usize)
    (hcall : interpolate.scan_close_brace_loop bytes k = .ok res) :
    match res with
    | none => findCloseBrace (xs.map toByte) = none
    | some close =>
      k.val ≤ close.val ∧ close.val < bytes.val.length ∧
      findCloseBrace (xs.map toByte) =
        some (sliceRange bytes k.val close.val, (sliceBytes bytes).drop (close.val + 1)) := by
  induction xs generalizing k res with
  | nil =>
    have hge : ¬ k < bytes.len := by
      have := List.drop_eq_nil_iff.mp htail; simp; omega
    rw [interpolate.scan_close_brace_loop.eq_def] at hcall
    simp only [hge, ↓reduceIte, Result.ok.injEq] at hcall
    subst hcall
    rfl
  | cons b rest ih =>
    obtain ⟨hlt, hat, k1, hadd, hrest⟩ := slice_step htail
    have hk1 : k1.val = k.val + 1 := next_inv hadd
    rw [interpolate.scan_close_brace_loop.eq_def] at hcall
    simp only [hlt, ↓reduceIte, hat, bind_ok] at hcall
    by_cases hbr : b = 125#u8
    · subst hbr
      simp only [↓reduceIte, Result.ok.injEq] at hcall
      subst hcall
      have hlt' : k.val < bytes.val.length := by simpa using hlt
      refine ⟨Nat.le_refl _, hlt', ?_⟩
      simp only [List.map_cons, findCloseBrace, toByte, sliceRange_empty]
      have h125 : (UInt8.ofNat (125#u8 : Std.U8).val == 125) = true := rfl
      simp only [h125, ↓reduceIte, drop_sliceBytes, ← hk1, hrest]
    · simp only [hbr, ↓reduceIte, hadd, bind_ok] at hcall
      have hne125 : (toByte b == (125 : UInt8)) = false := by
        have h125 : (125 : UInt8) = toByte 125#u8 := rfl
        rw [h125, beq_eq_false_iff_ne, ne_eq, toByte_eq_iff]
        exact hbr
      have hrec := ih k1 hrest res hcall
      cases res with
      | none =>
        simp only [List.map_cons, findCloseBrace, hne125, Bool.false_eq_true, ↓reduceIte, hrec]
        rfl
      | some close =>
        obtain ⟨hle1, hbd, hfc⟩ := hrec
        have hat' : bytes.val[k.val]? = some b := read_inv hat
        refine ⟨by omega, hbd, ?_⟩
        simp only [List.map_cons, findCloseBrace, hne125, Bool.false_eq_true, ↓reduceIte, hfc,
          Option.map_some]
        rw [sliceRange_cons hat' (by omega), ← hk1]

private theorem find_ref_ok (bytes : Slice Std.U8) (pos next : Std.Usize)
    (c : Std.U8) (more : List Std.U8)
    (hnext : (pos + 1#usize : Result Std.Usize) = .ok next)
    (htail : bytes.val.drop next.val = c :: more)
    (res : Option (Std.Usize × Std.Usize × Std.Usize))
    (hcall : interpolate.find_ref bytes pos = .ok res) :
    match res with
    | none => findRef ((c :: more).map toByte) = none
    | some (cs, ce, np) =>
      cs.val ≤ ce.val ∧ ce.val ≤ bytes.val.length ∧
      next.val < np.val ∧ np.val ≤ bytes.val.length ∧
      findRef ((c :: more).map toByte) =
        some (sliceRange bytes cs.val ce.val, (sliceBytes bytes).drop np.val) := by
  obtain ⟨hlt, hat, n2, hadd2, hmore⟩ := slice_step htail
  have hnext_val : next.val = pos.val + 1 := next_inv hnext
  have hn2_val : n2.val = next.val + 1 := next_inv hadd2
  have hnext_lt : next.val < bytes.val.length := by simpa using hlt
  have hge_false : ¬ next ≥ bytes.len := by simp; omega
  unfold interpolate.find_ref at hcall
  rw [hnext, bind_ok] at hcall
  simp only [hge_false, ↓reduceIte, hat, bind_ok] at hcall
  by_cases hbrace : c = 123#u8
  · subst hbrace
    simp only [↓reduceIte] at hcall
    obtain ⟨p2, hp2, hcall⟩ := bind_inv hcall
    have hp2_eq : p2 = n2 := by
      have hp2v : p2.val = pos.val + 2 := add_inv hp2
      exact UScalar.eq_of_val_eq (by omega)
    subst p2
    obtain ⟨oc, hoc, hcall⟩ := bind_inv hcall
    have hcb := scan_close_brace_loop_ok bytes n2 more hmore oc hoc
    have h123 : (toByte 123#u8 == (123 : UInt8)) = true := rfl
    cases oc with
    | none =>
      simp only [Result.ok.injEq] at hcall
      subst hcall
      simpa [findRef, h123] using hcb
    | some close =>
      obtain ⟨np, hnp, hres⟩ := bind_inv hcall
      simp only [Result.ok.injEq] at hres
      subst hres
      obtain ⟨hle, hbd, hfc⟩ := hcb
      have hnp_val : np.val = close.val + 1 := next_inv hnp
      refine ⟨hle, Nat.le_of_lt hbd, by omega, by omega, ?_⟩
      simpa [findRef, h123, hnp_val] using hfc
  · simp only [hbrace, ↓reduceIte] at hcall
    obtain ⟨end_, hend, hcall⟩ := bind_inv hcall
    have hsc := scan_cap_end_loop_ok bytes next end_ (Nat.le_of_lt hnext_lt) (c :: more) htail hend
    obtain ⟨hle, hbd, hrg, hdp⟩ := hsc
    have hne123 : (toByte c == (123 : UInt8)) = false := by
      have h123 : (123 : UInt8) = toByte 123#u8 := rfl
      rw [h123, beq_eq_false_iff_ne, ne_eq, toByte_eq_iff]
      exact hbrace
    by_cases heq : end_ = next
    · subst heq
      simp only [↓reduceIte, Result.ok.injEq] at hcall
      subst hcall
      rw [sliceRange_empty, List.map_cons] at hrg
      simp only [List.map_cons, findRef, hne123, Bool.false_eq_true, ↓reduceIte, ← hrg]
      rfl
    · simp only [heq, ↓reduceIte, Result.ok.injEq] at hcall
      subst hcall
      have hlt_end : next.val < end_.val := by
        have : end_.val ≠ next.val := fun e => heq (UScalar.eq_of_val_eq e)
        omega
      have hne_rg : sliceRange bytes next.val end_.val ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp [sliceRange] at hlen
        omega
      have hne_tw : ((c :: more).map toByte).takeWhile isCapLetter ≠ [] := by
        rw [← hrg]; exact hne_rg
      have hemp : (((c :: more).map toByte).takeWhile isCapLetter).isEmpty = false := by
        cases h : ((c :: more).map toByte).takeWhile isCapLetter with
        | nil => exact absurd h hne_tw
        | cons _ _ => rfl
      refine ⟨hle, hbd, hlt_end, hbd, ?_⟩
      simp only [List.map_cons, findRef, hne123, Bool.false_eq_true, ↓reduceIte]
      rw [← List.map_cons, hemp]
      simp only [Bool.false_eq_true, ↓reduceIte, ← hrg, ← hdp]

/-! ## 3. Decimal & Capture-Name Resolution (`parse_decimal`, `slice_eq`, `find_name`, `resolve_ref`) -/

private theorem uscalar_sub_inv {ty : UScalarTy} {x y z : UScalar ty}
    (h : (x - y : Result (UScalar ty)) = .ok z) : z.val = x.val - y.val := by
  change UScalar.sub x y = .ok z at h
  unfold UScalar.sub at h
  split at h <;> simp at h
  subst z
  have hx := x.hBounds
  change (BitVec.ofNat ty.numBits (x.val - y.val)).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cast_u8_usize (x : Std.U8) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx : x.val < 256 := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.Usize_numBits_eq, h] <;>
    exact Nat.mod_eq_of_lt (by omega)

private def DigitsSpec (bs : List UInt8) (accNat : Nat) : interpolate.ParsedNumber → Prop
  | .NotNumber => parseDigits bs accNat = none
  | .OutOfRange => ∃ n, parseDigits bs accNat = some n ∧ Usize.max < n
  | .Group g => parseDigits bs accNat = some g.val

private def DecimalSpec (bs : List UInt8) : interpolate.ParsedNumber → Prop
  | .NotNumber => parseDecimal bs = none
  | .OutOfRange => ∃ n, parseDecimal bs = some n ∧ Usize.max < n
  | .Group g => parseDecimal bs = some g.val

private theorem parse_decimal_loop_ok (bytes : Slice Std.U8) (end_ j acc : Std.Usize)
    (overflow : Bool) (hbound : j.val ≤ end_.val ∧ end_.val ≤ bytes.val.length)
    (accNat : Nat) (hacc : if overflow then Usize.max < accNat else accNat = acc.val)
    (res : interpolate.ParsedNumber)
    (hcall : interpolate.parse_decimal_loop bytes end_ acc overflow j = .ok res) :
    DigitsSpec (sliceRange bytes j.val end_.val) accNat res := by
  generalize hk : end_.val - j.val = rem
  induction rem generalizing j acc overflow accNat with
  | zero =>
    have hge : ¬ j < end_ := by simp; omega
    rw [interpolate.parse_decimal_loop.eq_def] at hcall
    simp only [hge, ↓reduceIte] at hcall
    have heq : j.val = end_.val := by omega
    rw [heq, sliceRange_empty]
    cases overflow with
    | true =>
      simp only [↓reduceIte, Result.ok.injEq] at hcall hacc
      subst hcall
      exact ⟨accNat, rfl, hacc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hcall hacc
      subst hcall
      simp [DigitsSpec, parseDigits, hacc]
  | succ r ih =>
    have hlt : j < end_ := by simp; omega
    rw [interpolate.parse_decimal_loop.eq_def] at hcall
    simp only [hlt, ↓reduceIte] at hcall
    obtain ⟨b, hat, hcall⟩ := bind_inv hcall
    have hat' : bytes.val[j.val]? = some b := read_inv hat
    rw [is_digit_ok, bind_ok] at hcall
    rw [sliceRange_cons hat' (by omega)]
    cases hdig : isDigit (toByte b) with
    | false =>
      simp only [hdig, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hcall
      subst hcall
      simp [DigitsSpec, parseDigits, hdig]
    | true =>
      simp only [hdig, ↓reduceIte] at hcall
      obtain ⟨sub, hsub, hcall⟩ := bind_inv hcall
      have hsub_val : sub.val = b.val - 48 := uscalar_sub_inv hsub
      obtain ⟨d, hd_cast, hcall⟩ := bind_inv hcall
      have hd_val : d.val = b.val - 48 := by
        simp only [lift, Result.ok.injEq] at hd_cast
        subst hd_cast
        rw [cast_u8_usize, hsub_val]
      obtain ⟨omul, homul, hcall⟩ := bind_inv hcall
      obtain ⟨⟨acc1, ov1⟩, hpair, hcall⟩ := bind_inv hcall
      obtain ⟨j1, hj1, hcall⟩ := bind_inv hcall
      have hj1_val : j1.val = j.val + 1 := next_inv hj1
      have htoNat : (toByte b).toNat - 48 = d.val := by rw [toByte_toNat, hd_val]
      have hstep : if ov1 then Usize.max < accNat * 10 + d.val else accNat * 10 + d.val = acc1.val := by
        simp only [lift, Result.ok.injEq] at homul
        subst homul
        have hmul_spec := Usize.checked_mul_bv_spec acc 10#usize
        cases hm : Usize.checked_mul acc 10#usize with
        | none =>
          rw [hm] at hpair hmul_spec
          simp only [Result.ok.injEq, Prod.mk.injEq] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          simp only [↓reduceIte]
          cases overflow with
          | true => simp at hacc; omega
          | false => simp at hacc hmul_spec; omega
        | some scaled =>
          rw [hm] at hpair hmul_spec
          obtain ⟨oadd, hoadd, hpair⟩ := bind_inv hpair
          simp only [lift, Result.ok.injEq] at hoadd
          subst hoadd
          have hadd_spec := Usize.checked_add_bv_spec scaled d
          cases ha : Usize.checked_add scaled d with
          | none =>
            rw [ha] at hpair hadd_spec
            simp only [Result.ok.injEq, Prod.mk.injEq] at hpair
            obtain ⟨rfl, rfl⟩ := hpair
            simp only [↓reduceIte]
            cases overflow with
            | true => simp at hacc; omega
            | false => simp at hacc hmul_spec hadd_spec; omega
          | some nxt =>
            rw [ha] at hpair hadd_spec
            simp only [Result.ok.injEq, Prod.mk.injEq] at hpair
            obtain ⟨rfl, rfl⟩ := hpair
            cases overflow with
            | true => simp at hacc ⊢; omega
            | false => simp at hacc hmul_spec hadd_spec ⊢; omega
      have hrec := ih j1 acc1 ov1 (by omega) (accNat * 10 + d.val) hstep hcall (by omega)
      rw [hj1_val] at hrec
      cases res <;> simpa [DigitsSpec, parseDigits, hdig, htoNat] using hrec

private theorem parse_decimal_ok (bytes : Slice Std.U8) (start end_ : Std.Usize)
    (hbound : start.val ≤ end_.val ∧ end_.val ≤ bytes.val.length)
    (res : interpolate.ParsedNumber)
    (hcall : interpolate.parse_decimal bytes start end_ = .ok res) :
    DecimalSpec (sliceRange bytes start.val end_.val) res := by
  unfold interpolate.parse_decimal at hcall
  by_cases hge : start ≥ end_
  · simp only [hge, ↓reduceIte, Result.ok.injEq] at hcall
    subst hcall
    have heq : start.val = end_.val := by simp at hge; omega
    rw [heq, sliceRange_empty]; rfl
  · simp only [hge, ↓reduceIte] at hcall
    have hlt : start.val < end_.val := by simp at hge; omega
    obtain ⟨b, hat, hcall⟩ := bind_inv hcall
    have hat' : bytes.val[start.val]? = some b := read_inv hat
    rw [sliceRange_cons hat' hlt]
    by_cases hplus : b = 43#u8
    · subst hplus
      simp only [↓reduceIte] at hcall
      obtain ⟨first, hfirst, hcall⟩ := bind_inv hcall
      have hf_val : first.val = start.val + 1 := next_inv hfirst
      have h43 : (toByte 43#u8 == (43 : UInt8)) = true := rfl
      by_cases hfge : first ≥ end_
      · simp only [hfge, ↓reduceIte, Result.ok.injEq] at hcall
        subst hcall
        have heq : start.val + 1 = end_.val := by simp at hfge; omega
        rw [heq, sliceRange_empty]
        simp [DecimalSpec, parseDecimal, h43]
      · simp only [hfge, ↓reduceIte] at hcall
        have hflt : first.val < end_.val := by simp at hfge; omega
        have hnext_lt : start.val + 1 < bytes.val.length := by omega
        have hc : bytes.val[start.val + 1]? = some bytes.val[start.val + 1] :=
          List.getElem?_eq_getElem hnext_lt
        have hrec := parse_decimal_loop_ok bytes end_ first 0#usize false (by omega) 0 rfl res hcall
        rw [hf_val, sliceRange_cons hc (by omega)] at hrec
        rw [sliceRange_cons hc (by omega)]
        cases res <;> simpa [DecimalSpec, DigitsSpec, parseDecimal, h43] using hrec
    · simp only [hplus, ↓reduceIte, bind_ok] at hcall
      have hne43 : (toByte b == (43 : UInt8)) = false := by
        have h43 : (43 : UInt8) = toByte 43#u8 := rfl
        rw [h43, beq_eq_false_iff_ne, ne_eq, toByte_eq_iff]
        exact hplus
      simp only [hge, ↓reduceIte] at hcall
      have hrec := parse_decimal_loop_ok bytes end_ start 0#usize false hbound 0 rfl res hcall
      rw [sliceRange_cons hat' hlt] at hrec
      cases res <;> simpa [DecimalSpec, DigitsSpec, parseDecimal, hne43] using hrec

private theorem slice_eq_loop_ok (a : Slice Std.U8) (a_start : Std.Usize)
    (b : Slice Std.U8) (b_start len i : Std.Usize) (res : Bool)
    (_ha : a_start.val + len.val ≤ a.val.length)
    (_hb : b_start.val + len.val ≤ b.val.length)
    (hi : i.val ≤ len.val)
    (hcall : interpolate.slice_eq_loop a a_start b b_start len i = .ok res) :
    res = decide (sliceRange a (a_start.val + i.val) (a_start.val + len.val) =
                  sliceRange b (b_start.val + i.val) (b_start.val + len.val)) := by
  generalize hk : len.val - i.val = rem
  induction rem generalizing i with
  | zero =>
    have hge : ¬ i < len := by simp; omega
    rw [interpolate.slice_eq_loop.eq_def] at hcall
    simp only [hge, ↓reduceIte, Result.ok.injEq] at hcall
    subst hcall
    have heq : i.val = len.val := by omega
    rw [heq, sliceRange_empty, sliceRange_empty]; rfl
  | succ r ih =>
    have hlt : i < len := by simp; omega
    rw [interpolate.slice_eq_loop.eq_def] at hcall
    simp only [hlt, ↓reduceIte] at hcall
    obtain ⟨ia, hia, hcall⟩ := bind_inv hcall
    obtain ⟨xa, hxa, hcall⟩ := bind_inv hcall
    obtain ⟨ib, hib, hcall⟩ := bind_inv hcall
    obtain ⟨xb, hxb, hcall⟩ := bind_inv hcall
    have hia_val : ia.val = a_start.val + i.val := add_inv hia
    have hib_val : ib.val = b_start.val + i.val := add_inv hib
    have hxa' : a.val[a_start.val + i.val]? = some xa := hia_val ▸ read_inv hxa
    have hxb' : b.val[b_start.val + i.val]? = some xb := hib_val ▸ read_inv hxb
    rw [sliceRange_cons hxa' (by omega), sliceRange_cons hxb' (by omega)]
    by_cases hne : xa != xb
    · simp only [hne, ↓reduceIte, Result.ok.injEq] at hcall
      subst hcall
      have hne' : toByte xa ≠ toByte xb := by
        rw [ne_eq, toByte_eq_iff]; intro e; subst e; simp at hne
      simp [hne']
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcall
      have heq_x : xa = xb := UScalar.eq_of_val_eq (by simpa using hne)
      subst heq_x
      obtain ⟨i1, hi1, hcall⟩ := bind_inv hcall
      have hi1_val : i1.val = i.val + 1 := next_inv hi1
      have hrec := ih i1 (by omega) hcall (by omega)
      rw [hrec]
      simp [hi1_val, Nat.add_assoc]

private theorem slice_eq_ok (a : Slice Std.U8) (a_start a_end : Std.Usize)
    (b : Slice Std.U8) (b_start b_end : Std.Usize) (res : Bool)
    (ha : a_start.val ≤ a_end.val ∧ a_end.val ≤ a.val.length)
    (hb : b_start.val ≤ b_end.val ∧ b_end.val ≤ b.val.length)
    (hcall : interpolate.slice_eq a a_start a_end b b_start b_end = .ok res) :
    res = decide (sliceRange a a_start.val a_end.val = sliceRange b b_start.val b_end.val) := by
  unfold interpolate.slice_eq at hcall
  obtain ⟨la, hla, hcall⟩ := bind_inv hcall
  obtain ⟨lb, hlb, hcall⟩ := bind_inv hcall
  have hla_val : la.val = a_end.val - a_start.val := uscalar_sub_inv hla
  have hlb_val : lb.val = b_end.val - b_start.val := uscalar_sub_inv hlb
  by_cases hne : la != lb
  · simp only [hne, ↓reduceIte, Result.ok.injEq] at hcall
    subst hcall
    have hne_val : la.val ≠ lb.val := fun e => by
      have : la = lb := UScalar.eq_of_val_eq e
      subst this; simp at hne
    have hne_len : (sliceRange a a_start.val a_end.val).length ≠ (sliceRange b b_start.val b_end.val).length := by
      simp only [sliceRange, List.length_map, List.length_take, List.length_drop]
      omega
    have hne_eq : sliceRange a a_start.val a_end.val ≠ sliceRange b b_start.val b_end.val :=
      fun e => hne_len (congrArg List.length e)
    simp [hne_eq]
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcall
    have heq_l : la = lb := UScalar.eq_of_val_eq (by simpa using hne)
    have hrec := slice_eq_loop_ok a a_start b b_start la 0#usize res
      (by omega) (by rw [heq_l]; omega) (by simp) hcall
    have hea : a_start.val + la.val = a_end.val := by omega
    have heb : b_start.val + la.val = b_end.val := by rw [heq_l]; omega
    simpa [hea, heb] using hrec

private theorem matches_span_ok (name_bytes : Slice Std.U8) (span : Option (Std.Usize × Std.Usize))
    (bytes : Slice Std.U8) (start end_ : Std.Usize) (res : Bool)
    (hsp : ∀ ns ne, span = some (ns, ne) → ns.val ≤ ne.val ∧ ne.val ≤ name_bytes.val.length)
    (hbd : start.val ≤ end_.val ∧ end_.val ≤ bytes.val.length)
    (hcall : interpolate.matches_span name_bytes span bytes start end_ = .ok res) :
    res = (decodeSpan name_bytes span == some (sliceRange bytes start.val end_.val)) := by
  unfold interpolate.matches_span at hcall
  cases span with
  | none =>
    simp only [Result.ok.injEq] at hcall; subst hcall; rfl
  | some p =>
    rcases p with ⟨ns, ne⟩
    have h := slice_eq_ok bytes start end_ name_bytes ns ne res hbd (hsp ns ne rfl) hcall
    rw [h]
    simp only [decodeSpan]
    by_cases heq : sliceRange bytes start.val end_.val = sliceRange name_bytes ns.val ne.val
    · simp [heq]
    · simp [heq, Ne.symm heq]

private theorem find_name_loop_ok (name_bytes : Slice Std.U8)
    (name_spans : Slice (Option (Std.Usize × Std.Usize)))
    (bytes : Slice Std.U8) (start end_ i : Std.Usize)
    (xs : List (Option (Std.Usize × Std.Usize)))
    (htail : name_spans.val.drop i.val = xs)
    (hvalid : SpansValid name_bytes name_spans)
    (hbd : start.val ≤ end_.val ∧ end_.val ≤ bytes.val.length)
    (res : Option Std.Usize)
    (hcall : interpolate.find_name_loop name_bytes name_spans bytes start end_ i = .ok res) :
    res.map UScalar.val =
      ((xs.map (decodeSpan name_bytes)).findIdx? (· == some (sliceRange bytes start.val end_.val))).map (· + i.val) := by
  induction xs generalizing i with
  | nil =>
    have hge : ¬ i < name_spans.len := by
      have := List.drop_eq_nil_iff.mp htail; simp; omega
    rw [interpolate.find_name_loop.eq_def] at hcall
    simp only [hge, ↓reduceIte, Result.ok.injEq] at hcall
    subst hcall
    rfl
  | cons sp rest ih =>
    obtain ⟨hlt, hat, i1, hadd, hrest⟩ := slice_step htail
    have hi1 : i1.val = i.val + 1 := next_inv hadd
    have hsp_mem : sp ∈ name_spans.val := List.mem_of_getElem? (read_inv hat)
    rw [interpolate.find_name_loop.eq_def] at hcall
    simp only [hlt, ↓reduceIte, hat, bind_ok] at hcall
    obtain ⟨b, hm, hcall⟩ := bind_inv hcall
    have hm' := matches_span_ok name_bytes sp bytes start end_ b
      (fun ns ne e => hvalid ns ne (e ▸ hsp_mem)) hbd hm
    rw [hm'] at hcall
    cases heq : (decodeSpan name_bytes sp == some (sliceRange bytes start.val end_.val)) with
    | true =>
      simp only [heq, ↓reduceIte, Result.ok.injEq] at hcall
      subst hcall
      simp [List.findIdx?_cons, heq]
    | false =>
      simp only [heq, Bool.false_eq_true, ↓reduceIte, hadd, bind_ok] at hcall
      have hrec := ih i1 hrest hcall
      rw [hrec]
      simp only [List.map_cons, List.findIdx?_cons, heq, Bool.false_eq_true, ↓reduceIte, hi1]
      cases (rest.map (decodeSpan name_bytes)).findIdx? (· == some (sliceRange bytes start.val end_.val)) with
      | none => rfl
      | some k => simp [Nat.add_assoc, Nat.add_comm]

private theorem resolve_ref_ok (name_bytes : Slice Std.U8)
    (name_spans : Slice (Option (Std.Usize × Std.Usize)))
    (bytes : Slice Std.U8) (start end_ : Std.Usize)
    (hvalid : SpansValid name_bytes name_spans)
    (hbd : start.val ≤ end_.val ∧ end_.val ≤ bytes.val.length)
    (res : Option Std.Usize)
    (hcall : interpolate.resolve_ref name_bytes name_spans bytes start end_ = .ok res) :
    res.map UScalar.val =
      resolveRef (decodeNames name_bytes name_spans) (sliceRange bytes start.val end_.val) := by
  unfold interpolate.resolve_ref at hcall
  obtain ⟨pn, hpn, hcall⟩ := bind_inv hcall
  have hdec := parse_decimal_ok bytes start end_ hbd pn hpn
  unfold resolveRef decodeNames
  cases pn with
  | Group g =>
    change parseDecimal _ = some g.val at hdec
    rw [hdec]
    simp only [List.length_map]
    by_cases hlt : g < name_spans.len
    · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hcall
      subst hcall
      have hlt' : g.val < name_spans.val.length := by simpa using hlt
      simp [hlt']
    · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hcall
      subst hcall
      have hge' : ¬ g.val < name_spans.val.length := by simpa using hlt
      simp [hge']
  | OutOfRange =>
    obtain ⟨n, hn, hbig⟩ := hdec
    rw [hn]
    simp only [Result.ok.injEq] at hcall
    subst hcall
    have hcap := name_spans.property
    have hge : name_spans.val.length ≤ n := by omega
    simp [hge]
  | NotNumber =>
    change parseDecimal _ = none at hdec
    rw [hdec]
    have hfn := find_name_loop_ok name_bytes name_spans bytes start end_ 0#usize name_spans.val (by simp) hvalid hbd res hcall
    simpa using hfn

/-! ## 4. Group Slot Interning (`intern_group`) -/

private theorem vec_push_val {T : Type} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = .ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h <;> simp at h
  subst v'; simp

private theorem vec_is_empty_ok {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.is_empty v = .ok v.val.isEmpty := by
  unfold alloc.vec.Vec.is_empty
  cases hv : v.val <;> simp [hv]

private theorem idxOf_append_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} {a : α} (h : a ∉ xs) :
    (xs ++ ys).idxOf a = xs.length + ys.idxOf a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hne : x ≠ a := fun e => h (e ▸ List.mem_cons_self)
    have hnot : a ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
    simp only [List.cons_append, List.idxOf_cons, beq_eq_false_iff_ne.mpr hne,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, ih hnot]
    omega

private theorem intern_group_loop_ok (groups : alloc.vec.Vec Std.Usize) (group i : Std.Usize)
    (xs : List Std.Usize) (htail : groups.val.drop i.val = xs)
    (hpre : group.val ∉ (groups.val.take i.val).map UScalar.val)
    (slot : Std.Usize) (groups' : alloc.vec.Vec Std.Usize)
    (hcall : interpolate.intern_group_loop groups group i = .ok (slot, groups')) :
    (slot.val, groups'.val.map UScalar.val) = internGroup (groups.val.map UScalar.val) group.val := by
  induction xs generalizing i with
  | nil =>
    have hge : ¬ i < alloc.vec.Vec.len groups := by
      have := List.drop_eq_nil_iff.mp htail; simp [alloc.vec.Vec.len]; omega
    rw [interpolate.intern_group_loop.eq_def] at hcall
    simp only [hge, ↓reduceIte] at hcall
    obtain ⟨g1, hpush, hres⟩ := bind_inv hcall
    simp only [Result.ok.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    have hle : groups.val.length ≤ i.val := List.drop_eq_nil_iff.mp htail
    have htake : groups.val.take i.val = groups.val := List.take_of_length_le hle
    rw [htake] at hpre
    have hpush_val : g1.val = groups.val ++ [group] := vec_push_val hpush
    simp [internGroup, hpre, alloc.vec.Vec.len, hpush_val]
  | cons x rest ih =>
    have hlen_tail := congrArg List.length htail
    simp only [List.length_drop, List.length_cons] at hlen_tail
    have hi_lt : i.val < groups.val.length := by omega
    have hlt : i < alloc.vec.Vec.len groups := by
      simp only [alloc.vec.Vec.len]; simpa using hi_lt
    have hx : groups.val[i.val]? = some x := by
      simpa using congrArg List.head? htail
    have hat : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) groups i = .ok x := by
      exact read_at (xs := groups.slice) hx
    rw [interpolate.intern_group_loop.eq_def] at hcall
    simp only [hlt, ↓reduceIte, hat, bind_ok] at hcall
    by_cases heq : x = group
    · subst heq
      simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      have hmem : x.val ∈ groups.val.map UScalar.val :=
        List.mem_map.mpr ⟨x, List.mem_of_getElem? hx, rfl⟩
      have hidx : (groups.val.map UScalar.val).idxOf x.val = i.val := by
        have hsplit : groups.val = groups.val.take i.val ++ x :: rest := by
          rw [← htail, List.take_append_drop]
        conv_lhs => rw [hsplit, List.map_append, List.map_cons]
        rw [idxOf_append_not_mem hpre]
        simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi_lt)]
      simp [internGroup, hmem, hidx]
    · simp only [heq, ↓reduceIte] at hcall
      obtain ⟨i1, hadd, hcall⟩ := bind_inv hcall
      have hi1_val : i1.val = i.val + 1 := next_inv hadd
      have hrest : groups.val.drop i1.val = rest := by
        rw [hi1_val, ← List.drop_drop, htail]; rfl
      have hpre1 : group.val ∉ (groups.val.take i1.val).map UScalar.val := by
        have htake1 : groups.val.take i1.val = groups.val.take i.val ++ [x] := by
          rw [hi1_val, List.take_add_one, hx]; simp
        rw [htake1, List.map_append, List.map_cons, List.map_nil]
        intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hpre h1
        · simp at h2
          exact heq (UScalar.eq_of_val_eq h2.symm)
      exact ih i1 hrest hpre1 hcall

/-! ## 5. Main Loop & Top-Level `parse_correct` -/

private theorem parse_loop_ok (name_bytes : Slice Std.U8)
    (name_spans : Slice (Option (Std.Usize × Std.Usize)))
    (bytes : Slice Std.U8)
    (hvalid : SpansValid name_bytes name_spans)
    (pieces : alloc.vec.Vec interpolate.RawPiece)
    (groups : alloc.vec.Vec Std.Usize)
    (cur : alloc.vec.Vec Std.U8)
    (pos : Std.Usize)
    (hpos : pos.val ≤ bytes.val.length)
    (pieces' : alloc.vec.Vec interpolate.RawPiece)
    (groups' : alloc.vec.Vec Std.Usize)
    (cur' : alloc.vec.Vec Std.U8)
    (hcall : interpolate.parse_loop name_bytes name_spans bytes pieces groups cur pos =
      .ok (pieces', groups', cur')) :
    ⟨flush (cur'.val.map toByte) (pieces'.val.map decodePiece), groups'.val.map UScalar.val⟩ =
      parseLoop (decodeNames name_bytes name_spans)
        ((sliceBytes bytes).drop pos.val)
        (cur.val.map toByte)
        (groups.val.map UScalar.val)
        (pieces.val.map decodePiece) := by
  generalize hk : bytes.val.length - pos.val = rem
  induction rem using Nat.strongRecOn generalizing pieces groups cur pos with
  | ind r ih =>
    cases hr : r with
    | zero =>
      have hge : ¬ pos < bytes.len := by simp; omega
      rw [interpolate.parse_loop.eq_def] at hcall
      simp only [hge, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl, rfl⟩ := hcall
      have heq : pos.val = bytes.val.length := by omega
      have hnil : (sliceBytes bytes).drop pos.val = [] := by
        simp [sliceBytes, heq]
      rw [hnil, parseLoop.eq_def]
    | succ r' =>
      have hlt : pos < bytes.len := by simp; omega
      have hdrop : bytes.val.drop pos.val = bytes.val[pos.val]'(by omega) :: bytes.val.drop (pos.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      generalize hb_eq : bytes.val[pos.val]'(by omega) = b at hdrop
      obtain ⟨_, hat, next, hadd, htail⟩ := slice_step hdrop
      have hnext_val : next.val = pos.val + 1 := next_inv hadd
      have hsb_drop : (sliceBytes bytes).drop pos.val = toByte b :: (sliceBytes bytes).drop next.val := by
        rw [drop_sliceBytes, hdrop, List.map_cons, ← drop_sliceBytes, hnext_val]
      rw [hsb_drop, parseLoop.eq_def]
      rw [interpolate.parse_loop.eq_def] at hcall
      simp only [hlt, ↓reduceIte, hat, bind_ok] at hcall
      by_cases hdollar : b != 36#u8
      · have hne36 : toByte b ≠ (36 : UInt8) := by
          have h36 : (36 : UInt8) = toByte 36#u8 := rfl
          rw [h36, ne_eq, toByte_eq_iff]; intro e; subst e; simp at hdollar
        have hdollar' : (toByte b != (36 : UInt8)) = true := bne_iff_ne.mpr hne36
        simp only [hdollar, ↓reduceIte] at hcall
        simp only [hdollar', ↓reduceIte]
        obtain ⟨cur1, hcur1, hcall⟩ := bind_inv hcall
        obtain ⟨pos1, hpos1, hcall⟩ := bind_inv hcall
        have hpos1_eq : pos1 = next := UScalar.eq_of_val_eq (by rw [next_inv hpos1, hnext_val])
        subst pos1
        have hrec := ih r' (by omega) pieces groups cur1 next (by omega) hcall (by omega)
        simpa [vec_push_val hcur1] using hrec
      · have hb36 : b = 36#u8 := UScalar.eq_of_val_eq (by simpa using hdollar)
        have hdollar' : (toByte b != (36 : UInt8)) = false := by rw [hb36]; rfl
        simp only [hdollar, Bool.false_eq_true, ↓reduceIte, hadd, bind_ok] at hcall
        simp only [hdollar', Bool.false_eq_true, ↓reduceIte]
        by_cases hge_next : next ≥ bytes.len
        · simp only [hge_next, ↓reduceIte] at hcall
          obtain ⟨cur1, hcur1, hcall⟩ := bind_inv hcall
          have hnext_end : next.val = bytes.val.length := by simp at hge_next; omega
          have hnil : (sliceBytes bytes).drop next.val = [] := by simp [sliceBytes, hnext_end]
          rw [hnil]
          have hge2 : ¬ next < bytes.len := by simp; omega
          rw [interpolate.parse_loop.eq_def] at hcall
          simp only [hge2, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hcall
          obtain ⟨rfl, rfl, rfl⟩ := hcall
          simp [vec_push_val hcur1, toByte]
        · simp only [hge_next, ↓reduceIte] at hcall
          have hnext_lt : next.val < bytes.val.length := by simp at hge_next; omega
          have hdrop2 : bytes.val.drop next.val =
              bytes.val[next.val]'hnext_lt :: bytes.val.drop (next.val + 1) :=
            List.drop_eq_getElem_cons hnext_lt
          generalize hc_eq : bytes.val[next.val]'hnext_lt = c at hdrop2
          obtain ⟨_, hat2, n2, hadd2, htail2⟩ := slice_step hdrop2
          have hn2_val : n2.val = next.val + 1 := next_inv hadd2
          have hsb2 : (sliceBytes bytes).drop next.val = toByte c :: (sliceBytes bytes).drop n2.val := by
            rw [drop_sliceBytes, hdrop2, List.map_cons, ← drop_sliceBytes, hn2_val]
          rw [hsb2]
          simp only [hat2, bind_ok] at hcall
          by_cases hc36 : c = 36#u8
          · have hc36' : (toByte c == (36 : UInt8)) = true := by rw [hc36]; rfl
            simp only [hc36, ↓reduceIte] at hcall
            simp only [hc36', ↓reduceIte]
            obtain ⟨cur1, hcur1, hcall⟩ := bind_inv hcall
            obtain ⟨n2', hn2', hcall⟩ := bind_inv hcall
            have hn2_eq : n2' = n2 := UScalar.eq_of_val_eq (by rw [next_inv hn2', hn2_val])
            subst n2'
            have hrec := ih (bytes.val.length - n2.val) (by omega) pieces groups cur1 n2 (by omega) hcall rfl
            simpa [vec_push_val hcur1, toByte] using hrec
          · have hc36' : (toByte c == (36 : UInt8)) = false := by
              have h36 : (36 : UInt8) = toByte 36#u8 := rfl
              rw [h36, beq_eq_false_iff_ne, ne_eq, toByte_eq_iff]; exact hc36
            simp only [hc36, ↓reduceIte] at hcall
            simp only [hc36', Bool.false_eq_true, ↓reduceIte]
            obtain ⟨oref, horef, hcall⟩ := bind_inv hcall
            have hfr := find_ref_ok bytes pos next c (bytes.val.drop (next.val + 1)) hadd hdrop2 oref horef
            have hmap_eq : (c :: bytes.val.drop (next.val + 1)).map toByte =
                toByte c :: (sliceBytes bytes).drop n2.val := by
              rw [List.map_cons, ← drop_sliceBytes, hn2_val]
            rw [hmap_eq] at hfr
            cases oref with
            | none =>
              rw [hfr]
              obtain ⟨cur1, hcur1, hcall⟩ := bind_inv hcall
              have hrec := ih (bytes.val.length - next.val) (by omega) pieces groups cur1 next (by omega) hcall rfl
              rw [hsb2] at hrec
              simpa [vec_push_val hcur1, toByte] using hrec
            | some tup =>
              rcases tup with ⟨cs, ce, np⟩
              obtain ⟨hcs_le, hce_bd, hnp_gt, hnp_bd, hfr_eq⟩ := hfr
              rw [hfr_eq]
              simp only
              obtain ⟨ores, hores, hcall⟩ := bind_inv hcall
              have hrr := resolve_ref_ok name_bytes name_spans bytes cs ce hvalid ⟨hcs_le, hce_bd⟩ ores hores
              cases ores with
              | none =>
                simp only [Option.map_none] at hrr
                rw [← hrr]
                exact ih (bytes.val.length - np.val) (by omega) pieces groups cur np hnp_bd hcall rfl
              | some g =>
                simp only [Option.map_some] at hrr
                rw [← hrr]
                dsimp only at hcall ⊢
                rw [vec_is_empty_ok, bind_ok] at hcall
                obtain ⟨⟨pieces1, cur1⟩, hfl, hcall⟩ := bind_inv hcall
                have hfl_eq : pieces1.val.map decodePiece = flush (cur.val.map toByte) (pieces.val.map decodePiece) ∧
                    cur1.val = [] := by
                  unfold flush
                  cases hcur_v : cur.val with
                  | nil =>
                    simp only [hcur_v, List.isEmpty_nil, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hfl
                    obtain ⟨rfl, rfl⟩ := hfl
                    simp [hcur_v]
                  | cons hd tl =>
                    simp only [hcur_v, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hfl
                    obtain ⟨p2, hp2, hres⟩ := bind_inv hfl
                    simp only [Result.ok.injEq, Prod.mk.injEq] at hres
                    obtain ⟨rfl, rfl⟩ := hres
                    refine ⟨?_, rfl⟩
                    simp [vec_push_val hp2, decodePiece, hcur_v]
                obtain ⟨⟨slot, groups1⟩, hint, hcall⟩ := bind_inv hcall
                have hint_eq := intern_group_loop_ok groups g 0#usize groups.val (by simp) (by simp) slot groups1 hint
                obtain ⟨pieces2, hp2, hcall⟩ := bind_inv hcall
                have hrec := ih (bytes.val.length - np.val) (by omega) pieces2 groups1 cur1 np hnp_bd hcall rfl
                rw [← hint_eq]
                simpa [vec_push_val hp2, decodePiece, hfl_eq.1, hfl_eq.2] using hrec

theorem parse_correct (name_bytes : Slice Std.U8)
    (name_spans : Slice (Option (Std.Usize × Std.Usize)))
    (bytes : Slice Std.U8)
    (hvalid : SpansValid name_bytes name_spans)
    (out : interpolate.RawTemplate)
    (hcall : interpolate.parse name_bytes name_spans bytes = .ok out) :
    decodeTemplate out =
      parseBytes (decodeNames name_bytes name_spans) (sliceBytes bytes) := by
  unfold interpolate.parse at hcall
  obtain ⟨⟨pieces, groups, cur⟩, hloop, hcall⟩ := bind_inv hcall
  have hmain := parse_loop_ok name_bytes name_spans bytes hvalid
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
    (by simp) pieces groups cur hloop
  have hout : decodeTemplate out =
      ⟨flush (cur.val.map toByte) (pieces.val.map decodePiece), groups.val.map UScalar.val⟩ := by
    obtain ⟨b, hb, hcall⟩ := bind_inv hcall
    rw [vec_is_empty_ok, Result.ok.injEq] at hb
    subst hb
    unfold flush decodeTemplate
    cases hcur : cur.val with
    | nil =>
      simp only [hcur, List.isEmpty_nil, ↓reduceIte, Result.ok.injEq] at hcall
      subst hcall; simp
    | cons hd tl =>
      simp only [hcur, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨p1, hp1, hres⟩ := bind_inv hcall
      simp only [Result.ok.injEq] at hres
      subst hres
      simp [vec_push_val hp1, decodePiece, hcur]
  rw [hout, hmain]
  rfl

theorem parse_groups_nodup (name_bytes : Slice Std.U8)
    (name_spans : Slice (Option (Std.Usize × Std.Usize)))
    (bytes : Slice Std.U8) (hvalid : SpansValid name_bytes name_spans)
    (out : interpolate.RawTemplate)
    (hcall : interpolate.parse name_bytes name_spans bytes = .ok out) :
    (out.groups.val.map UScalar.val).Nodup := by
  have h := congrArg RawTemplate.groups (parse_correct name_bytes name_spans bytes hvalid out hcall)
  simp only [decodeTemplate] at h
  rw [h]
  exact groups_nodup (decodeNames name_bytes name_spans) (sliceBytes bytes)

theorem parse_groups_lt (name_bytes : Slice Std.U8)
    (name_spans : Slice (Option (Std.Usize × Std.Usize)))
    (bytes : Slice Std.U8) (hvalid : SpansValid name_bytes name_spans)
    (out : interpolate.RawTemplate)
    (hcall : interpolate.parse name_bytes name_spans bytes = .ok out) :
    ∀ g ∈ out.groups.val, g.val < name_spans.val.length := by
  have h := congrArg RawTemplate.groups (parse_correct name_bytes name_spans bytes hvalid out hcall)
  simp only [decodeTemplate] at h
  intro g hg
  have hmem : g.val ∈ (parseBytes (decodeNames name_bytes name_spans) (sliceBytes bytes)).groups := by
    rw [← h]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
  simpa [decodeNames] using groups_lt (decodeNames name_bytes name_spans) (sliceBytes bytes) g.val hmem

theorem parse_groups_dedup (name_bytes : Slice Std.U8)
    (name_spans : Slice (Option (Std.Usize × Std.Usize)))
    (bytes : Slice Std.U8) (hvalid : SpansValid name_bytes name_spans)
    (out : interpolate.RawTemplate)
    (hcall : interpolate.parse name_bytes name_spans bytes = .ok out) :
    out.groups.val.map UScalar.val =
      dedup [] (refs (decodeNames name_bytes name_spans) (sliceBytes bytes)) := by
  have h := congrArg RawTemplate.groups (parse_correct name_bytes name_spans bytes hvalid out hcall)
  simp only [decodeTemplate] at h
  rw [h]
  exact groups_eq_dedup (decodeNames name_bytes name_spans) (sliceBytes bytes)

#print axioms parse_correct
#print axioms parse_groups_nodup
#print axioms parse_groups_lt
#print axioms parse_groups_dedup
end GateStudy.TemplateProof
