import RegexIr
import Loops
import Frontend.PatternRecognize

/-!
# Aeneas Proof for `gate_codegen::regex_ir` (Step 6b-ii)

Connects the Aeneas-extracted production Rust bytecode compiler
(`gate-codegen/src/regex_ir.rs`) directly to Tier-1 `Contract.Pattern`:
- `is_always_start_anchored_correct`: extracted `regex_ir.is_always_start_anchored`
  matches `Contract.Pattern.isAnchored` on every `CoreExpr`.
- `compile_program_correct`: whenever extracted `regex_ir.compile_program`
  returns `some prog`, its instruction vector and entry PC decode verbatim to
  `Contract.Pattern.compileRaw` (and hence `Contract.Pattern.compileProgram`).
- `extracted_paired`, `extracted_anchored`, `extracted_recognizes`,
  `extracted_main`: immediate corollaries combining extraction with
  `Frontend.PatternPairing` and `Frontend.PatternRecognize`.
-/

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.Spec GateStudy.Contract.Pattern
open GateStudy.TDFA GateStudy.PatternPairing GateStudy.PatternRecognize

namespace GateStudy.LoweringProof

/-! ## 1. Decoding Extracted `regex_ir` Values -/

def decodeExpr : regex_ir.CoreExpr → CoreExpr
  | .Empty => .empty
  | .Fail => .fail
  | .Class mask => .class_ mask.val
  | .Start => .start
  | .End => .end_
  | .Capture group sub => .capture group.val (decodeExpr sub)
  | .Concat a b => .concat (decodeExpr a) (decodeExpr b)
  | .Alt a b => .alt (decodeExpr a) (decodeExpr b)
  | .Repeat sub min max greedy =>
    .repeat_ (decodeExpr sub) min.val (max.map UScalar.val) greedy

def decodeInst : regex_ir.Inst → RawInst
  | .Fail => .fail
  | .Accept => .accept
  | .Fork a b => .fork a.val b.val
  | .BeginPath d => .beginPath d.val
  | .EndPath d => .endPath d.val
  | .Save s d => .save s.val d.val
  | .Byte lo hi d => .byte (UInt8.ofNat lo.val) (UInt8.ofNat hi.val) d.val

/-! ## 2. Start-Anchoring Proof -/

theorem is_always_start_anchored_correct (e : regex_ir.CoreExpr) {b : Bool}
    (h : regex_ir.is_always_start_anchored e = .ok b) :
    b = isAnchored (decodeExpr e) := by
  induction e generalizing b with
  | Empty | Fail | Class _ | Start | End =>
    rw [regex_ir.is_always_start_anchored] at h
    simp [decodeExpr, isAnchored] at h ⊢
    exact h
  | Capture _ sub ih =>
    rw [regex_ir.is_always_start_anchored] at h
    exact ih h
  | Concat a _ iha _ =>
    rw [regex_ir.is_always_start_anchored] at h
    exact iha h
  | Alt a b iha ihb =>
    rw [regex_ir.is_always_start_anchored] at h
    obtain ⟨b1, ha, rest⟩ := bind_inv h
    have h1 := iha ha
    subst h1
    simp only [decodeExpr, isAnchored]
    cases hb1 : isAnchored (decodeExpr a)
    · simp only [hb1, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at rest
      simp [rest.symm]
    · simp only [hb1, ↓reduceIte] at rest
      simpa using ihb rest
  | Repeat sub min max greedy ih =>
    rw [regex_ir.is_always_start_anchored] at h
    simp only [decodeExpr, isAnchored]
    by_cases hpos : min > 0#u32
    · simp only [hpos, ↓reduceIte] at h
      have hgt : min.val > 0 := by scalar_tac
      simp only [hgt, decide_true, Bool.true_and]
      exact ih h
    · simp only [hpos, ↓reduceIte, Result.ok.injEq] at h
      have h0 : ¬ (min.val > 0) := by scalar_tac
      simp [h0, h.symm]

/-! ## 3. Primitive Aeneas Helper Lemmas -/

private theorem push_inst_some {code code1 : alloc.vec.Vec regex_ir.Inst}
    {inst : regex_ir.Inst} {limit id : Usize}
    (h : regex_ir.push_inst code inst limit = .ok (some id, code1)) :
    id.val = code.val.length ∧ code1.val = code.val ++ [inst] := by
  unfold regex_ir.push_inst at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨c1, hpush, hret⟩ := bind_inv h
    simp at hret
    rcases hret with ⟨rfl, rfl⟩
    unfold alloc.vec.Vec.push at hpush
    dsimp only at hpush
    split at hpush <;> simp at hpush
    subst c1
    exact ⟨rfl, by simp⟩

private theorem vec_index_mut_val {T : Type} {v : alloc.vec.Vec T} {slot : Usize} {u : T}
    {back : T → alloc.vec.Vec T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v slot = .ok (u, back))
    (x : T) : (back x).val = v.val.set slot.val x := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨y, f⟩, hread, heq⟩ := bind_inv h
  change Slice.index_mut_usize v.slice slot = .ok (y, f) at hread
  obtain ⟨z, _, hset⟩ := bind_inv hread
  simp at hset heq
  obtain ⟨_, rfl⟩ := hset
  change Result.ok (y, fun a => (⟨v.slice.set slot a⟩ : alloc.vec.Vec T)) = Result.ok (u, back) at heq
  simp at heq
  obtain ⟨_, rfl⟩ := heq
  simp [alloc.vec.Vec.val]

private theorem u8_add_one {a b : U8} (h : (a + 1#u8 : Result U8) = .ok b) :
    b.val = a.val + 1 := by
  change UScalar.add a 1#u8 = Result.ok b at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst b
  simp

private theorem u32_sub_one {a b : U32} (h : (a - 1#u32 : Result U32) = .ok b) :
    b.val = a.val - 1 := by
  change UScalar.sub a 1#u32 = Result.ok b at h
  unfold UScalar.sub at h
  split at h <;> simp at h
  subst b
  change (BitVec.ofNat 32 (a.val - 1)).toNat = a.val - 1
  rw [BitVec.toNat_ofNat]
  have ha : a.val < 2 ^ 32 := a.hBounds
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_sub_val {a b c : U32} (h : (a - b : Result U32) = .ok c) :
    c.val = a.val - b.val := by
  change UScalar.sub a b = Result.ok c at h
  unfold UScalar.sub at h
  split at h <;> simp at h
  subst c
  change (BitVec.ofNat 32 (a.val - b.val)).toNat = a.val - b.val
  rw [BitVec.toNat_ofNat]
  have ha : a.val < 2 ^ 32 := a.hBounds
  exact Nat.mod_eq_of_lt (by omega)

private theorem bit_set_wp (mask : U128) (b : U8) (hb : b.val < 128) :
    regex_ir.bit_set mask b ⦃ res => res = bitSet mask.val b.val ⦄ := by
  unfold regex_ir.bit_set
  step
  step
  have hval : i1.val = (mask.val >>> b.val) &&& 1 := by
    rw [i1_post, UScalar.val_and, i_post]; rfl
  unfold bitSet
  by_cases h0 : i1 = 0#u128
  · have hv0 : i1.val = 0 := by rw [h0]; rfl
    rw [hv0] at hval
    simp [h0, ← hval]
  · have hv0 : i1.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
    rw [hval] at hv0
    have hl : (i1 != 0#u128) = true := bne_iff_ne.mpr h0
    have hr : (((mask.val >>> b.val) &&& 1) != 0) = true := bne_iff_ne.mpr hv0
    exact hl.trans hr.symm

private theorem bit_set_correct (mask : U128) (b : U8) {res : Bool}
    (hb : b.val < 128) (h : regex_ir.bit_set mask b = .ok res) :
    res = bitSet mask.val b.val := by
  have wp := bit_set_wp mask b hb
  rwa [h, WP.spec_ok] at wp

private theorem find_run_end_loop_correct (mask : U128) (hi res : U8)
    (hhi : hi.val < 128) (h : regex_ir.find_run_end_loop mask hi = .ok res) :
    res.val = findRunEnd mask.val hi.val := by
  rw [regex_ir.find_run_end_loop.eq_def] at h
  rw [findRunEnd.eq_def]
  by_cases hlt : hi < 127#u8
  · have hlt' : hi.val < 127 := by scalar_tac
    simp only [hlt, ↓reduceIte] at h
    simp only [hlt', ↓reduceIte]
    obtain ⟨i, hadd, rest⟩ := bind_inv h
    have hi_val : i.val = hi.val + 1 := u8_add_one hadd
    obtain ⟨b, hbit, rest2⟩ := bind_inv rest
    have hb_eq : b = bitSet mask.val (hi.val + 1) := by
      rw [← hi_val]; exact bit_set_correct mask i (by omega) hbit
    subst hb_eq
    cases hbv : bitSet mask.val (hi.val + 1)
    · simp only [hbv, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at rest2 ⊢
      exact congrArg UScalar.val rest2.symm
    · simp only [hbv, ↓reduceIte] at rest2 ⊢
      rw [← hi_val]
      exact find_run_end_loop_correct mask i res (by omega) rest2
  · have hlt' : ¬ (hi.val < 127) := by scalar_tac
    simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
    simp only [hlt', ↓reduceIte]
    exact congrArg UScalar.val h.symm
termination_by 127 - hi.val
decreasing_by omega

private theorem compile_class_loop_correct
    (code code' : alloc.vec.Vec regex_ir.Inst) (mask : U128) (next limit : Usize)
    (entry : Option Usize) (b : U8) (res : Usize)
    (h : regex_ir.compile_class_loop code mask next limit entry b = .ok (some res, code')) :
    code'.val.map decodeInst =
      (compileClassLoop (code.val.map decodeInst) mask.val next.val (entry.map UScalar.val) b.val).1 ∧
    res.val =
      (compileClassLoop (code.val.map decodeInst) mask.val next.val (entry.map UScalar.val) b.val).2 := by
  rw [regex_ir.compile_class_loop.eq_def] at h
  rw [compileClassLoop.eq_def]
  by_cases hb : b < 128#u8
  · have hb' : b.val < 128 := by scalar_tac
    simp only [hb, ↓reduceIte] at h
    simp only [hb', ↓reduceDIte]
    obtain ⟨b1, hbit, rest⟩ := bind_inv h
    have hb1 : b1 = bitSet mask.val b.val := bit_set_correct mask b hb' hbit
    subst hb1
    cases hbv : bitSet mask.val b.val
    · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at rest ⊢
      obtain ⟨b2, hadd, rest2⟩ := bind_inv rest
      have hb2 : b2.val = b.val + 1 := u8_add_one hadd
      rw [← hb2]
      exact compile_class_loop_correct code code' mask next limit entry b2 res rest2
    · simp only [hbv, ↓reduceIte] at rest ⊢
      obtain ⟨hi, hrun, rest1⟩ := bind_inv rest
      have hhi : hi.val = findRunEnd mask.val b.val := find_run_end_loop_correct mask b hi hb' hrun
      obtain ⟨⟨o, code1⟩, hpush, rest2⟩ := bind_inv rest1
      cases o with
      | none => simp at rest2
      | some id =>
        obtain ⟨hid, hcode1⟩ := push_inst_some hpush
        have hmap1 : code1.val.map decodeInst =
            code.val.map decodeInst ++ [RawInst.byte (UInt8.ofNat b.val) (UInt8.ofNat (findRunEnd mask.val b.val)) next.val] := by
          simp [hcode1, decodeInst, hhi]
        have hlen_id : id.val = (code.val.map decodeInst).length := by simp [hid]
        have hbounds := findRunEnd_bounds mask.val b.val hb'
        cases entry with
        | none =>
          simp only [Option.map_none] at rest2 ⊢
          by_cases h127 : hi = 127#u8
          · have h127' : (findRunEnd mask.val b.val == 127) = true := by
              have : hi.val = 127 := by rw [h127]; rfl
              simp [← hhi, this]
            simp only [h127, ↓reduceIte] at rest2
            simp only [h127', ↓reduceIte]
            have ih := compile_class_loop_correct code1 code' mask next limit (some id) 128#u8 res rest2
            have h128 : (128#u8).val = 128 := rfl
            simpa only [hmap1, hlen_id, h128, Option.map_some] using ih
          · have h127' : (findRunEnd mask.val b.val == 127) = false := by
              have : hi.val ≠ 127 := fun e => h127 (UScalar.eq_of_val_eq e)
              simp [← hhi, this]
            simp only [h127, ↓reduceIte] at rest2
            simp only [h127', Bool.false_eq_true, ↓reduceIte]
            obtain ⟨b2, hadd, rest3⟩ := bind_inv rest2
            have hb2 : b2.val = findRunEnd mask.val b.val + 1 := by rw [u8_add_one hadd, hhi]
            have ih := compile_class_loop_correct code1 code' mask next limit (some id) b2 res rest3
            simpa only [hmap1, hlen_id, hb2, Option.map_some] using ih
        | some prev =>
          simp only [Option.map_some] at rest2 ⊢
          obtain ⟨⟨o1, code2⟩, hpush2, rest3⟩ := bind_inv rest2
          cases o1 with
          | none => simp at rest3
          | some id2 =>
            obtain ⟨hid2, hcode2⟩ := push_inst_some hpush2
            have hmap2 : code2.val.map decodeInst =
                (code.val.map decodeInst ++
                  [RawInst.byte (UInt8.ofNat b.val) (UInt8.ofNat (findRunEnd mask.val b.val)) next.val]) ++
                  [RawInst.fork prev.val (code.val.map decodeInst).length] := by
              simp [hcode2, hmap1, decodeInst, hlen_id]
            have hlen_id2 : id2.val =
                (code.val.map decodeInst ++
                  [RawInst.byte (UInt8.ofNat b.val) (UInt8.ofNat (findRunEnd mask.val b.val)) next.val]).length := by
              rw [hid2, ← hmap1, List.length_map]
            by_cases h127 : hi = 127#u8
            · have h127' : (findRunEnd mask.val b.val == 127) = true := by
                have : hi.val = 127 := by rw [h127]; rfl
                simp [← hhi, this]
              simp only [h127, ↓reduceIte] at rest3
              simp only [h127', ↓reduceIte]
              have ih := compile_class_loop_correct code2 code' mask next limit (some id2) 128#u8 res rest3
              have h128 : (128#u8).val = 128 := rfl
              simpa only [hmap2, hlen_id2, h128, Option.map_some] using ih
            · have h127' : (findRunEnd mask.val b.val == 127) = false := by
                have : hi.val ≠ 127 := fun e => h127 (UScalar.eq_of_val_eq e)
                simp [← hhi, this]
              simp only [h127, ↓reduceIte] at rest3
              simp only [h127', Bool.false_eq_true, ↓reduceIte]
              obtain ⟨b2, hadd, rest4⟩ := bind_inv rest3
              have hb2 : b2.val = findRunEnd mask.val b.val + 1 := by rw [u8_add_one hadd, hhi]
              have ih := compile_class_loop_correct code2 code' mask next limit (some id2) b2 res rest4
              simpa only [hmap2, hlen_id2, hb2, Option.map_some] using ih
  · have hb' : ¬ (b.val < 128) := by scalar_tac
    simp only [hb, ↓reduceIte] at h
    simp only [hb', ↓reduceDIte]
    cases entry with
    | none =>
      obtain ⟨hid, hcode'⟩ := push_inst_some h
      simp [hcode', hid, decodeInst]
    | some id =>
      simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
termination_by 128 - b.val
decreasing_by
  · omega
  · have : (128#u8).val = 128 := rfl; omega
  · omega
  · have : (128#u8).val = 128 := rfl; omega
  · omega

private theorem make_fork_correct (greedy : Bool) (body skip : Usize) {inst : regex_ir.Inst}
    (h : regex_ir.make_fork greedy body skip = .ok inst) :
    decodeInst inst = makeFork greedy body.val skip.val := by
  unfold regex_ir.make_fork at h
  cases greedy <;> simp [makeFork, decodeInst] at h ⊢ <;> subst h <;> rfl

/-! ## 4. Main Bytecode Compiler Proof -/

private theorem compile_optional_loop_correct
    (sub : regex_ir.CoreExpr) (limit : Usize)
    (ihsub : ∀ (code code' : alloc.vec.Vec regex_ir.Inst) (next res : Usize),
      regex_ir.compile_expr code sub next limit = .ok (some res, code') →
      code'.val.map decodeInst = (compileExpr (code.val.map decodeInst) (decodeExpr sub) next.val).1 ∧
      res.val = (compileExpr (code.val.map decodeInst) (decodeExpr sub) next.val).2)
    (code code' : alloc.vec.Vec regex_ir.Inst) (cont : Usize) (count : U32)
    (greedy : Bool) (res : Usize)
    (h : regex_ir.compile_optional_loop code sub cont count greedy limit = .ok (some res, code')) :
    code'.val.map decodeInst =
      (compileOptional (compileExpr · (decodeExpr sub) ·)
        (code.val.map decodeInst) cont.val count.val greedy).1 ∧
    res.val =
      (compileOptional (compileExpr · (decodeExpr sub) ·)
        (code.val.map decodeInst) cont.val count.val greedy).2 := by
  generalize hn : count.val = n
  induction n generalizing code cont count with
  | zero =>
    rw [regex_ir.compile_optional_loop.eq_def] at h
    have h0 : ¬ (count > 0#u32) := by scalar_tac
    simp only [h0, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [compileOptional]
  | succ k ih =>
    rw [regex_ir.compile_optional_loop.eq_def] at h
    have hpos : count > 0#u32 := by scalar_tac
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨⟨o, code1⟩, hsub, rest1⟩ := bind_inv h
    cases o with
    | none => simp at rest1
    | some id =>
      obtain ⟨hmap1, hid⟩ := ihsub code code1 cont id hsub
      obtain ⟨fi, hfk, rest2⟩ := bind_inv rest1
      have hfi := make_fork_correct greedy id cont hfk
      obtain ⟨⟨o1, code2⟩, hpush, rest3⟩ := bind_inv rest2
      cases o1 with
      | none => simp at rest3
      | some id1 =>
        obtain ⟨hid1, hcode2⟩ := push_inst_some hpush
        obtain ⟨count1, hsub1, rest4⟩ := bind_inv rest3
        have hc1 : count1.val = k := by rw [u32_sub_one hsub1]; omega
        have hmap2 : code2.val.map decodeInst =
            (compileExpr (code.val.map decodeInst) (decodeExpr sub) cont.val).1 ++
            [makeFork greedy (compileExpr (code.val.map decodeInst) (decodeExpr sub) cont.val).2 cont.val] := by
          simp [hcode2, hmap1, hfi, hid]
        have hid1' : id1.val = (compileExpr (code.val.map decodeInst) (decodeExpr sub) cont.val).1.length := by
          rw [hid1, ← hmap1, List.length_map]
        have hrec := ih code2 id1 count1 rest4 hc1
        simpa only [compileOptional, hmap2, hid1'] using hrec

private theorem compile_mandatory_loop_correct
    (sub : regex_ir.CoreExpr) (limit : Usize)
    (ihsub : ∀ (code code' : alloc.vec.Vec regex_ir.Inst) (next res : Usize),
      regex_ir.compile_expr code sub next limit = .ok (some res, code') →
      code'.val.map decodeInst = (compileExpr (code.val.map decodeInst) (decodeExpr sub) next.val).1 ∧
      res.val = (compileExpr (code.val.map decodeInst) (decodeExpr sub) next.val).2)
    (code code' : alloc.vec.Vec regex_ir.Inst) (cont : Usize) (count : U32)
    (res : Usize)
    (h : regex_ir.compile_mandatory_loop code sub cont count limit = .ok (some res, code')) :
    code'.val.map decodeInst =
      (compileMandatory (compileExpr · (decodeExpr sub) ·)
        (code.val.map decodeInst) cont.val count.val).1 ∧
    res.val =
      (compileMandatory (compileExpr · (decodeExpr sub) ·)
        (code.val.map decodeInst) cont.val count.val).2 := by
  generalize hn : count.val = n
  induction n generalizing code cont count with
  | zero =>
    rw [regex_ir.compile_mandatory_loop.eq_def] at h
    have h0 : ¬ (count > 0#u32) := by scalar_tac
    simp only [h0, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [compileMandatory]
  | succ k ih =>
    rw [regex_ir.compile_mandatory_loop.eq_def] at h
    have hpos : count > 0#u32 := by scalar_tac
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨⟨o, code1⟩, hsub, rest1⟩ := bind_inv h
    cases o with
    | none => simp at rest1
    | some id =>
      obtain ⟨hmap1, hid⟩ := ihsub code code1 cont id hsub
      obtain ⟨count1, hsub1, rest2⟩ := bind_inv rest1
      have hc1 : count1.val = k := by rw [u32_sub_one hsub1]; omega
      have hrec := ih code1 id count1 rest2 hc1
      simpa only [compileMandatory, hmap1, hid] using hrec

theorem compile_expr_correct (e : regex_ir.CoreExpr)
    (code code' : alloc.vec.Vec regex_ir.Inst) (next limit res : Usize)
    (h : regex_ir.compile_expr code e next limit = .ok (some res, code')) :
    code'.val.map decodeInst = (compileExpr (code.val.map decodeInst) (decodeExpr e) next.val).1 ∧
    res.val = (compileExpr (code.val.map decodeInst) (decodeExpr e) next.val).2 := by
  induction e generalizing code code' next res with
  | Empty =>
    rw [regex_ir.compile_expr.eq_def] at h
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [decodeExpr, compileExpr]
  | Fail | Start | End =>
    rw [regex_ir.compile_expr.eq_def] at h
    obtain ⟨hid, hcode'⟩ := push_inst_some h
    simp [decodeExpr, compileExpr, hcode', hid, decodeInst]
  | Class mask =>
    rw [regex_ir.compile_expr.eq_def] at h
    exact compile_class_loop_correct code code' mask next limit none 0#u8 res h
  | Capture group sub ih =>
    rw [regex_ir.compile_expr.eq_def] at h
    obtain ⟨o, hmul, rest1⟩ := bind_inv h
    simp only [lift, Result.ok.injEq] at hmul
    cases o with
    | none => simp at rest1
    | some base =>
      have hbase_val : base.val = 2 * group.val := by
        have hsp := Usize.checked_mul_bv_spec group 2#usize
        rw [hmul] at hsp
        have := hsp.2.1
        scalar_tac
      obtain ⟨o1, hadd, rest2⟩ := bind_inv rest1
      simp only [lift, Result.ok.injEq] at hadd
      cases o1 with
      | none => simp at rest2
      | some s =>
        have hs_val : s.val = 2 * group.val + 1 := by
          have hsp := Usize.checked_add_bv_spec base 1#usize
          rw [hadd] at hsp
          have := hsp.2.1
          scalar_tac
        obtain ⟨⟨o2, code1⟩, hpush1, rest3⟩ := bind_inv rest2
        cases o2 with
        | none => simp at rest3
        | some id =>
          obtain ⟨hid, hcode1⟩ := push_inst_some hpush1
          obtain ⟨⟨o3, code2⟩, hsub, rest4⟩ := bind_inv rest3
          cases o3 with
          | none => simp at rest4
          | some id1 =>
            obtain ⟨hmap2, hid1⟩ := ih code1 code2 id id1 hsub
            obtain ⟨hres, hcode'⟩ := push_inst_some rest4
            have hmap1 : code1.val.map decodeInst =
                code.val.map decodeInst ++ [RawInst.save (2 * group.val + 1) next.val] := by
              simp [hcode1, decodeInst, hs_val]
            have hid' : id.val = (code.val.map decodeInst).length := by simp [hid]
            rw [hmap1, hid'] at hmap2 hid1
            constructor
            · simp only [decodeExpr, compileExpr, hcode', List.map_append, List.map_singleton,
                decodeInst, hbase_val, hmap2, hid1]
            · simp only [decodeExpr, compileExpr, hres]
              rw [← List.length_map (f := decodeInst), hmap2]
  | Concat a b iha ihb =>
    rw [regex_ir.compile_expr.eq_def] at h
    obtain ⟨⟨o, code1⟩, hb, rest⟩ := bind_inv h
    cases o with
    | none => simp at rest
    | some id =>
      obtain ⟨hmap1, hid⟩ := ihb code code1 next id hb
      obtain ⟨hmap2, hres⟩ := iha code1 code' id res rest
      simp only [decodeExpr, compileExpr]
      rw [← hmap1, ← hid]
      exact ⟨hmap2, hres⟩
  | Alt a b iha ihb =>
    rw [regex_ir.compile_expr.eq_def] at h
    obtain ⟨⟨o, code1⟩, ha, rest1⟩ := bind_inv h
    cases o with
    | none => simp at rest1
    | some id =>
      obtain ⟨hmap1, hid⟩ := iha code code1 next id ha
      obtain ⟨⟨o1, code2⟩, hb, rest2⟩ := bind_inv rest1
      cases o1 with
      | none => simp at rest2
      | some id1 =>
        obtain ⟨hmap2, hid1⟩ := ihb code1 code2 next id1 hb
        obtain ⟨hres, hcode'⟩ := push_inst_some rest2
        constructor
        · simp only [decodeExpr, compileExpr, hcode', List.map_append, List.map_singleton,
            decodeInst]
          rw [hmap2, hid, hid1, hmap1]
        · simp only [decodeExpr, compileExpr, hres]
          rw [← List.length_map (f := decodeInst), hmap2, hmap1]
  | Repeat sub min max greedy ih =>
    rw [regex_ir.compile_expr.eq_def] at h
    cases max with
    | none =>
      obtain ⟨⟨o, code1⟩, hpush, rest1⟩ := bind_inv h
      cases o with
      | none => simp at rest1
      | some id =>
        obtain ⟨hid, hcode1⟩ := push_inst_some hpush
        obtain ⟨⟨o1, code2⟩, hsub, rest2⟩ := bind_inv rest1
        cases o1 with
        | none => simp at rest2
        | some id1 =>
          obtain ⟨hmap2, hid1⟩ := ih code1 code2 id id1 hsub
          obtain ⟨fi, hfk, rest3⟩ := bind_inv rest2
          have hfi := make_fork_correct greedy id1 next hfk
          obtain ⟨⟨_, back⟩, hmut, rest4⟩ := bind_inv rest3
          have hmap1 : code1.val.map decodeInst = code.val.map decodeInst ++ [RawInst.fail] := by
            simp [hcode1, decodeInst]
          have hid' : id.val = (code.val.map decodeInst).length := by simp [hid]
          rw [hmap1, hid'] at hmap2 hid1
          have hcode3 : (back fi).val.map decodeInst =
              (compileExpr (code.val.map decodeInst ++ [RawInst.fail]) (decodeExpr sub)
                (code.val.map decodeInst).length).1.set
                (code.val.map decodeInst).length
                (makeFork greedy
                  (compileExpr (code.val.map decodeInst ++ [RawInst.fail]) (decodeExpr sub)
                    (code.val.map decodeInst).length).2 next.val) := by
            rw [vec_index_mut_val hmut fi, List.map_set, hmap2, hid', hfi, hid1]
          simp only [decodeExpr, Option.map_none, compileExpr]
          by_cases hmin0 : min = 0#u32
          · have hmin0' : (min.val == 0) = true := by rw [hmin0]; rfl
            simp only [hmin0, ↓reduceIte] at rest4
            simp only [hmin0', ↓reduceIte]
            obtain ⟨hres, hcode'⟩ := push_inst_some rest4
            constructor
            · simp only [hcode', List.map_append, List.map_singleton, hcode3, hfi, hid1]
            · simp only [hres]
              rw [← List.length_map (f := decodeInst), hcode3]
          · have hmin0' : (min.val == 0) = false := by
              have : min.val ≠ 0 := fun e => hmin0 (UScalar.eq_of_val_eq e)
              simp [this]
            simp only [hmin0, ↓reduceIte] at rest4
            simp only [hmin0', Bool.false_eq_true, ↓reduceIte]
            obtain ⟨i1, hsub1, rest5⟩ := bind_inv rest4
            have hi1 : i1.val = min.val - 1 := u32_sub_one hsub1
            rw [regex_ir.compile_mandatory.eq_def] at rest5
            have hrec := compile_mandatory_loop_correct sub limit ih (back fi) code' id1 i1 res rest5
            simpa only [hcode3, hid1, hi1] using hrec
    | some hi =>
      simp only [decodeExpr, Option.map_some, compileExpr]
      by_cases hbad : hi < min
      · have hbad' : hi.val < min.val := by scalar_tac
        simp only [hbad, ↓reduceIte] at h
        simp only [hbad', ↓reduceIte]
        obtain ⟨hres, hcode'⟩ := push_inst_some h
        simp [hcode', hres, decodeInst]
      · have hbad' : ¬ (hi.val < min.val) := by scalar_tac
        simp only [hbad, ↓reduceIte] at h
        simp only [hbad', ↓reduceIte]
        obtain ⟨diff, hdiff, rest1⟩ := bind_inv h
        have hdiff_val : diff.val = hi.val - min.val := u32_sub_val hdiff
        obtain ⟨⟨o, code1⟩, hopt, rest2⟩ := bind_inv rest1
        cases o with
        | none => simp at rest2
        | some id =>
          rw [regex_ir.compile_optional.eq_def] at hopt
          obtain ⟨hmap1, hid⟩ := compile_optional_loop_correct sub limit ih code code1 next diff greedy id hopt
          rw [hdiff_val] at hmap1 hid
          change regex_ir.compile_mandatory code1 sub id min limit = .ok (some res, code') at rest2
          rw [regex_ir.compile_mandatory.eq_def] at rest2
          have hrec := compile_mandatory_loop_correct sub limit ih code1 code' id min res rest2
          simpa only [hmap1, hid] using hrec

/-- If extracted `regex_ir.compile_program` succeeds with `some prog`, its
    decoded instruction list and entry PC equal `Contract.Pattern.compileRaw`. -/
theorem compile_program_correct (e : regex_ir.CoreExpr) (limit : Usize)
    {prog : regex_ir.Program} (h : regex_ir.compile_program e limit = .ok (some prog)) :
    prog.code.val.map decodeInst = (compileRaw (decodeExpr e)).1 ∧
    prog.entry.val = (compileRaw (decodeExpr e)).2 := by
  unfold regex_ir.compile_program at h
  obtain ⟨⟨o, code⟩, hp0, r1⟩ := bind_inv h
  cases o with
  | none => simp at r1
  | some id =>
    obtain ⟨hid, hcode⟩ := push_inst_some hp0
    obtain ⟨⟨o1, code1⟩, hp1, r2⟩ := bind_inv r1
    cases o1 with
    | none => simp at r2
    | some id1 =>
      obtain ⟨hid1, hcode1⟩ := push_inst_some hp1
      obtain ⟨⟨o2, code2⟩, hexpr, r3⟩ := bind_inv r2
      cases o2 with
      | none => simp at r3
      | some id2 =>
        obtain ⟨hmap2, hid2⟩ := compile_expr_correct e code1 code2 id1 limit id2 hexpr
        obtain ⟨⟨o3, code3⟩, hp3, r4⟩ := bind_inv r3
        cases o3 with
        | none => simp at r4
        | some id3 =>
          obtain ⟨hid3, hcode3⟩ := push_inst_some hp3
          simp at r4
          subst r4
          have hnil : (alloc.vec.Vec.new regex_ir.Inst).val = [] := rfl
          have hid0 : id.val = 0 := by rw [hid, hnil]; rfl
          have hid1' : id1.val = 1 := by rw [hid1, hcode, hnil]; rfl
          have hmap1 : code1.val.map decodeInst = [RawInst.accept, RawInst.save 1 0] := by
            rw [hcode1, hcode, hnil]; simp [decodeInst, hid0]
          rw [hmap1, hid1'] at hmap2 hid2
          constructor
          · rw [hcode3, List.map_append, List.map_singleton]
            simp only [compileRaw, decodeInst, hmap2, hid2]; rfl
          · simp only [compileRaw, hid3]
            rw [← List.length_map (f := decodeInst), hmap2]

/-! ## 5. End-to-End Corollaries for Extracted `regex_ir` -/

theorem extracted_paired {e : regex_ir.CoreExpr} {limit : Usize} {prog : regex_ir.Program}
    (_ : regex_ir.compile_program e limit = .ok (some prog))
    (hwn : (decodeExpr e).WellNested) (gs : List Nat) :
    Pairing.Numbered (compileProgram (decodeExpr e)) gs :=
  compile_numbered hwn gs

theorem extracted_anchored {e : regex_ir.CoreExpr}
    (h : regex_ir.is_always_start_anchored e = .ok true) :
    Anchor.Anchored (compileProgram (decodeExpr e)) :=
  compile_anchored (is_always_start_anchored_correct e h).symm

theorem extracted_recognizes (e : regex_ir.CoreExpr) (p : TrieProof.Path128) :
    (Regex.search (compileProgram (decodeExpr e)) (TrieProof.bytes p)).isSome = true ↔
      Predicate.Search (EdgeProof.label p NumberedProof.anyByte)
        (evalBody p (decodeExpr e)) [] p :=
  compile_recognizes (decodeExpr e) p

theorem extracted_main {s t : AllocationProof.Adj} {v : Usize} {e : regex_ir.CoreExpr}
    {gs : List Nat}
    (pred : HostProof.PredicateCall s v (eraseBody (decodeExpr e)) t) :
    HostProof.MainCall s (.pattern (compileProgram (decodeExpr e)) gs) v t :=
  compile_main pred

#print axioms is_always_start_anchored_correct
#print axioms compile_expr_correct
#print axioms compile_program_correct
#print axioms extracted_paired
#print axioms extracted_anchored
#print axioms extracted_recognizes
#print axioms extracted_main
end GateStudy.LoweringProof
