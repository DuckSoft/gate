import Contract.Pattern
import TDFA.Pairing
import TDFA.Anchor

/-!
# Universal Pairing & Start-Anchoring for `Contract.Pattern.compileProgram` (Step 6b-ii)

Proves the two control-flow invariants required by the TDFA backend for every
program compiled from `CoreExpr`:
1. `compile_paired` / `compile_numbered`: every well-nested `CoreExpr` compiles
   to a program satisfying `TDFA.Pairing.Discipline` for group `0` and every
   explicit group `g`, discharging `TDFA.Tracking.Paired`.
2. `compile_anchored`: whenever `Contract.Pattern.isAnchored e = true`, the
   compiled program satisfies `TDFA.Anchor.Anchored`, justifying unanchored
   restart skipping in `TDFA.Stack` and `Tagged.LiveTrackProof`.
-/

open GateStudy.Spec GateStudy.Contract.Pattern GateStudy.TDFA

namespace GateStudy.PatternPairing

/-! ## 1. Common Helpers -/

theorem compileProgram_code_eq (e : CoreExpr) (q : Fin (compileProgram e).size)
    {inst : RawInst} (hget : (compileRaw e).1[q.val]? = some inst) :
    ∃ ht : inst.TargetsLt (compileProgram e).size,
      (compileProgram e).code q = inst.toInst (compileProgram e).size ht := by
  have hwf := (compileRaw_wf e).2.2.2.2 q.val q.isLt
  have heq : (compileRaw e).1[q.val]'q.isLt = inst := by
    rw [List.getElem?_eq_getElem q.isLt] at hget
    exact Option.some.inj hget
  refine ⟨heq ▸ hwf.1, ?_⟩
  simp only [compileProgram]
  cases heq
  rfl

private theorem compileClassLoop_no_accept (code : List RawInst) (mask next : Nat)
    (entry : Option Nat) (b : Nat) (hbase : Nat) (hle : hbase ≤ code.length)
    (hprev : ∀ i, hbase ≤ i → code[i]? ≠ some RawInst.accept) :
    ∀ i, hbase ≤ i → (compileClassLoop code mask next entry b).1[i]? ≠ some RawInst.accept := by
  rw [compileClassLoop.eq_def]
  by_cases hb : b < 128
  · simp only [hb, ↓reduceDIte]
    cases hbit : bitSet mask b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact compileClassLoop_no_accept code mask next entry (b + 1) hbase hle hprev
    · simp only [↓reduceIte]
      generalize hhi : findRunEnd mask b = hi
      have hbounds : b ≤ hi ∧ hi ≤ 127 := hhi ▸ findRunEnd_bounds mask b hb
      let code₁ := code ++ [RawInst.byte (UInt8.ofNat b) (UInt8.ofNat hi) next]
      have hprev₁ : ∀ i, hbase ≤ i → code₁[i]? ≠ some RawInst.accept := by
        intro i hge
        by_cases hlt : i < code.length
        · rw [List.getElem?_append_left hlt]; exact hprev i hge
        · by_cases heq : i = code.length
          · subst heq; simp [code₁]
          · rw [List.getElem?_eq_none (by simp [code₁]; omega)]; simp
      cases hentry : entry with
      | none =>
        exact compileClassLoop_no_accept code₁ mask next (some code.length)
          (if hi == 127 then 128 else hi + 1) hbase (by simp [code₁]; omega) hprev₁
      | some prev =>
        let code₂ := code₁ ++ [RawInst.fork prev code.length]
        have hprev₂ : ∀ i, hbase ≤ i → code₂[i]? ≠ some RawInst.accept := by
          intro i hge
          by_cases hlt : i < code₁.length
          · rw [List.getElem?_append_left hlt]; exact hprev₁ i hge
          · by_cases heq : i = code₁.length
            · subst heq; simp [code₂]
            · rw [List.getElem?_eq_none (by simp [code₂]; omega)]; simp
        exact compileClassLoop_no_accept code₂ mask next (some code₁.length)
          (if hi == 127 then 128 else hi + 1) hbase (by simp [code₂, code₁]; omega) hprev₂
  · simp only [hb, ↓reduceDIte]
    cases entry with
    | some _ => exact hprev
    | none =>
      intro i hge
      by_cases hlt : i < code.length
      · change (code ++ [RawInst.fail])[i]? ≠ some RawInst.accept
        rw [List.getElem?_append_left hlt]; exact hprev i hge
      · by_cases heq : i = code.length
        · subst heq; simp
        · change (code ++ [RawInst.fail])[i]? ≠ some RawInst.accept
          rw [List.getElem?_eq_none (by simp; omega)]; simp
termination_by 128 - b
decreasing_by
  · omega
  · split <;> omega
  · split <;> omega

private theorem compileOptional_region_aux
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat}
    (hreg : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (code : List RawInst) (cont count : Nat) (greedy : Bool) :
    Region code (compileOptional step code cont count greedy).1
      (compileOptional step code cont count greedy).2 cont caps := by
  induction count generalizing code cont with
  | zero =>
    simp only [compileOptional]
    exact ⟨Nat.le_refl _, fun _ _ => rfl, Or.inl rfl, fun _ hi hge => by omega⟩
  | succ k ih =>
    simp only [compileOptional]
    cases h1 : step code cont with
    | mk c₁ b₁ =>
      have r1 := hreg code cont; rw [h1] at r1; dsimp only at r1
      have hft : (makeFork greedy b₁ cont).TargetsIn code.length (c₁.length + 1) cont := by
        have hb : b₁ = cont ∨ (code.length ≤ b₁ ∧ b₁ < c₁.length + 1) := by
          rcases r1.entry_in with rfl | ⟨a, b⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨a, by omega⟩
        cases greedy <;> simp only [makeFork, RawInst.TargetsIn]
        · exact ⟨Or.inl rfl, hb⟩
        · exact ⟨hb, Or.inl rfl⟩
      have r2 := region_append_inst r1 hft (by cases greedy <;> trivial) (by cases greedy <;> trivial)
      exact region_chain r2 (ih _ _) (Or.inr ⟨r1.len_le, by simp⟩) (fun _ h => h) (fun _ h => h)

private theorem compileMandatory_region_aux
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat}
    (hreg : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (code : List RawInst) (cont count : Nat) :
    Region code (compileMandatory step code cont count).1
      (compileMandatory step code cont count).2 cont caps := by
  induction count generalizing code cont with
  | zero =>
    simp only [compileMandatory]
    exact ⟨Nat.le_refl _, fun _ _ => rfl, Or.inl rfl, fun _ hi hge => by omega⟩
  | succ k ih =>
    simp only [compileMandatory]
    cases h1 : step code cont with
    | mk c₁ b₁ =>
      have r1 := hreg code cont; rw [h1] at r1; dsimp only at r1
      exact region_chain r1 (ih c₁ b₁) r1.entry_in (fun _ h => h) (fun _ h => h)

private theorem compileOptional_no_accept
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat}
    (hreg : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (hstep : ∀ code next i, code.length ≤ i → (step code next).1[i]? ≠ some RawInst.accept)
    (code : List RawInst) (cont count : Nat) (greedy : Bool) :
    ∀ i, code.length ≤ i →
      (compileOptional step code cont count greedy).1[i]? ≠ some RawInst.accept := by
  induction count generalizing code cont with
  | zero =>
    intro i hge
    simp only [compileOptional]
    rw [List.getElem?_eq_none hge]; simp
  | succ k ih =>
    simp only [compileOptional]
    cases h1 : step code cont with
    | mk code₁ body =>
      have hne1 : ∀ i, code.length ≤ i → code₁[i]? ≠ some RawInst.accept := by
        intro i hge; have := hstep code cont i hge; simpa [h1] using this
      let code₂ := code₁ ++ [makeFork greedy body cont]
      have r2 := compileOptional_region_aux hreg code₂ code₁.length k greedy
      intro i hge
      by_cases hlt : i < code₂.length
      · rw [r2.prefix_eq i hlt]
        by_cases hlt1 : i < code₁.length
        · rw [List.getElem?_append_left hlt1]; exact hne1 i hge
        · have heq : i = code₁.length := by simp [code₂] at hlt; omega
          subst heq; cases greedy <;> simp [code₂, makeFork]
      · exact ih code₂ code₁.length i (by omega)

private theorem compileMandatory_no_accept
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat}
    (hreg : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (hstep : ∀ code next i, code.length ≤ i → (step code next).1[i]? ≠ some RawInst.accept)
    (code : List RawInst) (cont count : Nat) :
    ∀ i, code.length ≤ i →
      (compileMandatory step code cont count).1[i]? ≠ some RawInst.accept := by
  induction count generalizing code cont with
  | zero =>
    intro i hge
    simp only [compileMandatory]
    rw [List.getElem?_eq_none hge]; simp
  | succ k ih =>
    simp only [compileMandatory]
    cases h1 : step code cont with
    | mk code₁ c₁ =>
      have hne1 : ∀ i, code.length ≤ i → code₁[i]? ≠ some RawInst.accept := by
        intro i hge; have := hstep code cont i hge; simpa [h1] using this
      have r2 := compileMandatory_region_aux hreg code₁ c₁ k
      intro i hge
      by_cases hlt : i < code₁.length
      · rw [r2.prefix_eq i hlt]; exact hne1 i hge
      · exact ih code₁ c₁ i (by omega)

theorem compileExpr_no_accept (code : List RawInst) (e : CoreExpr) (next : Nat) :
    ∀ i, code.length ≤ i → (compileExpr code e next).1[i]? ≠ some RawInst.accept := by
  induction e generalizing code next with
  | empty =>
    intro i hge; simp only [compileExpr]; rw [List.getElem?_eq_none hge]; simp
  | fail | start | end_ =>
    intro i hge; simp only [compileExpr]
    by_cases heq : i = code.length
    · subst heq; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; simp
  | class_ mask =>
    simp only [compileExpr, compileClass]
    exact compileClassLoop_no_accept code mask next none 0 code.length (Nat.le_refl _)
      (fun i hge => by rw [List.getElem?_eq_none hge]; simp)
  | capture group sub ih =>
    simp only [compileExpr]
    cases h1 : compileExpr (code ++ [RawInst.save (2 * group + 1) next]) sub code.length with
    | mk code₂ bodyPc =>
      have r1 := compileExpr_region (code ++ [RawInst.save (2 * group + 1) next]) sub code.length
      rw [h1] at r1; dsimp only at r1
      have ih1 := ih (code ++ [RawInst.save (2 * group + 1) next]) code.length
      rw [h1] at ih1; dsimp only at ih1
      intro i hge
      by_cases hlt : i < code₂.length
      · rw [List.getElem?_append_left hlt]
        by_cases heq : i = code.length
        · subst heq; rw [r1.prefix_eq code.length (by simp)]; simp
        · exact ih1 i (by simp; omega)
      · by_cases heq : i = code₂.length
        · subst heq; simp
        · rw [List.getElem?_eq_none (by simp; omega)]; simp
  | concat a b iha ihb =>
    simp only [compileExpr]
    cases hb : compileExpr code b next with
    | mk code₁ bPc =>
      have ra := compileExpr_region code₁ a bPc
      have ihb' := ihb code next; rw [hb] at ihb'; dsimp only at ihb'
      intro i hge
      by_cases hlt : i < code₁.length
      · rw [ra.prefix_eq i hlt]; exact ihb' i hge
      · exact iha code₁ bPc i (by omega)
  | alt a b iha ihb =>
    simp only [compileExpr]
    cases ha : compileExpr code a next with
    | mk code₁ aPc =>
      cases hb : compileExpr code₁ b next with
      | mk code₂ bPc =>
        have rb := compileExpr_region code₁ b next; rw [hb] at rb; dsimp only at rb
        have iha' := iha code next; rw [ha] at iha'; dsimp only at iha'
        have ihb' := ihb code₁ next; rw [hb] at ihb'; dsimp only at ihb'
        intro i hge
        by_cases hlt2 : i < code₂.length
        · rw [List.getElem?_append_left hlt2]
          by_cases hlt1 : i < code₁.length
          · rw [rb.prefix_eq i hlt1]; exact iha' i hge
          · exact ihb' i (by omega)
        · by_cases heq : i = code₂.length
          · subst heq; simp
          · rw [List.getElem?_eq_none (by simp; omega)]; simp
  | repeat_ sub min max greedy ih =>
    simp only [compileExpr]
    have hreg : ∀ c n, Region c (compileExpr c sub n).1 (compileExpr c sub n).2 n sub.captures :=
      fun c n => compileExpr_region c sub n
    cases max with
    | some hi =>
      by_cases hbad : hi < min
      · simp only [hbad, ↓reduceIte]
        intro i hge
        by_cases heq : i = code.length
        · subst heq; simp
        · rw [List.getElem?_eq_none (by simp; omega)]; simp
      · simp only [hbad, ↓reduceIte]
        cases hopt : compileOptional (compileExpr · sub ·) code next (hi - min) greedy with
        | mk code₁ optPc =>
          have hno1 := compileOptional_no_accept hreg ih code next (hi - min) greedy
          rw [hopt] at hno1; dsimp only at hno1
          have rmand := compileMandatory_region_aux hreg code₁ optPc min
          intro i hge
          by_cases hlt : i < code₁.length
          · rw [rmand.prefix_eq i hlt]; exact hno1 i hge
          · exact compileMandatory_no_accept hreg ih code₁ optPc min i (by omega)
    | none =>
      cases hsub : compileExpr (code ++ [RawInst.fail]) sub code.length with
      | mk code₂ bodyPc =>
        have ih' := ih (code ++ [RawInst.fail]) code.length
        rw [hsub] at ih'; dsimp only at ih'
        let code₃ := code₂.set code.length (makeFork greedy bodyPc next)
        have hne3 : ∀ i, code.length ≤ i → code₃[i]? ≠ some RawInst.accept := by
          intro i hge
          by_cases heq : i = code.length
          · subst heq
            have rsub := compileExpr_region (code ++ [RawInst.fail]) sub code.length
            rw [hsub] at rsub; dsimp only at rsub
            have hlt₂ : code.length < code₂.length := by have := rsub.len_le; simp at this; omega
            rw [List.getElem?_set_self hlt₂]
            cases greedy <;> simp [makeFork]
          · rw [List.getElem?_set_ne (by omega)]
            exact ih' i (by simp; omega)
        cases hmin : (min == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have rmand := compileMandatory_region_aux hreg code₃ bodyPc (min - 1)
          intro i hge
          by_cases hlt : i < code₃.length
          · rw [rmand.prefix_eq i hlt]; exact hne3 i hge
          · exact compileMandatory_no_accept hreg ih code₃ bodyPc (min - 1) i (by omega)
        · simp only [↓reduceIte]
          intro i hge
          have hlen3 : code₃.length = code₂.length := List.length_set
          by_cases hlt : i < code₃.length
          · rw [List.getElem?_append_left hlt]; exact hne3 i hge
          · by_cases heq : i = code₃.length
            · subst heq
              have hget : (code₃ ++ [makeFork greedy bodyPc next])[code₃.length]? =
                  some (makeFork greedy bodyPc next) := by simp
              rw [hget]
              cases greedy <;> simp [makeFork]
            · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem compileRaw_accept_iff (e : CoreExpr) (i : Nat) :
    (compileRaw e).1[i]? = some RawInst.accept ↔ i = 0 := by
  constructor
  · intro h
    by_cases h0 : i = 0
    · exact h0
    · exfalso
      simp only [compileRaw] at h
      cases h1 : compileExpr [RawInst.accept, RawInst.save 1 0] e 1 with
      | mk code₁ body =>
        rw [h1] at h; dsimp only at h
        have hreg := compileExpr_region [RawInst.accept, RawInst.save 1 0] e 1
        rw [h1] at hreg; dsimp only at hreg
        have hno := compileExpr_no_accept [RawInst.accept, RawInst.save 1 0] e 1
        rw [h1] at hno; dsimp only at hno
        by_cases hlt : i < code₁.length
        · rw [List.getElem?_append_left hlt] at h
          by_cases h1' : i = 1
          · subst h1'; rw [hreg.prefix_eq 1 (by simp)] at h; simp at h
          · exact hno i (by simp; omega) h
        · by_cases heq : i = code₁.length
          · subst heq; simp at h
          · rw [List.getElem?_eq_none (by simp; omega)] at h; simp at h
  · rintro rfl
    exact (compileRaw_wf e).2.2.1

/-! ## 2. Capture Pairing (`TDFA.Pairing.Discipline`) -/

private theorem write_ne {g slot : Nat} {s : Pairing.Phase}
    (h0 : slot ≠ 2 * g) (h1 : slot ≠ 2 * g + 1) :
    Pairing.write g slot s = some s := by
  simp only [Pairing.write, h0, h1, ↓reduceIte]

private theorem wellNested_no_zero {e : CoreExpr} (h : e.WellNested) : 0 ∉ e.captures := by
  induction e with
  | capture g sub ih =>
    simp only [CoreExpr.WellNested, CoreExpr.captures, List.mem_cons] at h ⊢
    rintro (rfl | hmem)
    · exact h.1 rfl
    · exact ih h.2.2 hmem
  | concat a b iha ihb | alt a b iha ihb =>
    simp only [CoreExpr.WellNested, CoreExpr.captures, List.mem_append] at h ⊢
    rintro (ha | hb)
    · exact iha h.1 ha
    · exact ihb h.2 hb
  | repeat_ sub _ _ _ ih => exact ih h
  | _ => simp [CoreExpr.captures]

/-- Group `0` (whole match) satisfies `TDFA.Pairing.Discipline` for every
    well-nested `CoreExpr`. -/
theorem compile_paired_zero {e : CoreExpr} (hwn : e.WellNested) :
    Nonempty (Pairing.Discipline (compileProgram e) 0) := by
  have hno0 : 0 ∉ e.captures := wellNested_no_zero hwn
  have hwf := compileRaw_wf e
  have hreg := compileExpr_region [RawInst.accept, RawInst.save 1 0] e 1
  have hnoacc := compileExpr_no_accept [RawInst.accept, RawInst.save 1 0] e 1
  cases h1 : compileExpr [RawInst.accept, RawInst.save 1 0] e 1 with
  | mk code₁ body =>
    rw [h1] at hreg hnoacc; dsimp only at hreg hnoacc
    have hraw : compileRaw e = (code₁ ++ [RawInst.save 0 body], code₁.length) := by
      simp [compileRaw, h1]
    have hlen₁ : 2 ≤ code₁.length := hreg.len_le
    have hbody_bounds : body = 1 ∨ (2 ≤ body ∧ body < code₁.length) := hreg.entry_in
    have hent : (compileProgram e).entry.val = code₁.length := by
      simp [compileProgram, hraw]
    refine ⟨{
      allows := fun q s =>
        if q.val = 0 then s = .complete
        else if q.val = code₁.length then s = .absent
        else s = .active
      init := by simp [hent, show code₁.length ≠ 0 by omega]
      localStep := fun q s ctrl => ?_
    }⟩
    have hq_lt : q.val < code₁.length + 1 := by
      have := q.isLt; simpa [compileProgram, hraw] using this
    by_cases hq0 : q.val = 0
    · simp only [hq0, ↓reduceIte] at ctrl
      have hget : (compileRaw e).1[q.val]? = some RawInst.accept := by
        rw [hq0]; exact hwf.2.2.1
      obtain ⟨_, hrc⟩ := compileProgram_code_eq e q hget
      rw [hrc]; simp [RawInst.toInst, Pairing.closed, ctrl]
    · by_cases hqe : q.val = code₁.length
      · simp only [hqe, ↓reduceIte] at ctrl
        have hget : (compileRaw e).1[q.val]? = some (RawInst.save 0 body) := by
          simp [hraw, hqe]
        obtain ⟨_, hrc⟩ := compileProgram_code_eq e q hget
        rw [hrc]
        refine ⟨.active, by simp [Pairing.write], ?_⟩
        have hb0 : body ≠ 0 := by rcases hbody_bounds with rfl | ⟨a, _⟩ <;> omega
        have hbe : body ≠ code₁.length := by rcases hbody_bounds with rfl | ⟨_, b⟩ <;> omega
        simp [hb0, hbe]
      · simp only [hq0, hqe, ↓reduceIte] at ctrl
        have hq_lt1 : q.val < code₁.length := by omega
        by_cases hq1 : q.val = 1
        · have hget : (compileRaw e).1[q.val]? = some (RawInst.save 1 0) := by
            rw [hq1]; exact hwf.2.2.2.1
          obtain ⟨_, hrc⟩ := compileProgram_code_eq e q hget
          rw [hrc]
          exact ⟨.complete, by simp [Pairing.write, ctrl], by simp⟩
        · have hq_ge2 : 2 ≤ q.val := by omega
          have ⟨ht, _, hs⟩ := hreg.insts_ok q.val hq_lt1 hq_ge2
          have hget : (compileRaw e).1[q.val]? = some (code₁[q.val]'hq_lt1) := by
            simp only [hraw, List.getElem?_append_left hq_lt1, List.getElem?_eq_getElem hq_lt1]
          have hna : code₁[q.val]'hq_lt1 ≠ RawInst.accept := fun h =>
            hnoacc q.val hq_ge2 (by rw [List.getElem?_eq_getElem hq_lt1, h])
          have htarget_ok : ∀ d, (d = 1 ∨ (2 ≤ d ∧ d < code₁.length)) →
              d ≠ 0 ∧ d ≠ code₁.length := fun d hd => by
            rcases hd with rfl | ⟨a, b⟩ <;> omega
          cases hinst : code₁[q.val]'hq_lt1 with
          | fail =>
            obtain ⟨_, hrc⟩ := compileProgram_code_eq e q (hinst ▸ hget)
            rw [hrc]; trivial
          | accept => exact False.elim (hna hinst)
          | fork a b =>
            rw [hinst] at ht
            obtain ⟨_, hrc⟩ := compileProgram_code_eq e q (hinst ▸ hget)
            rw [hrc]
            have ⟨ha0, hae⟩ := htarget_ok a ht.1
            have ⟨hb0, hbe⟩ := htarget_ok b ht.2
            simp [RawInst.toInst, ha0, hae, hb0, hbe, ctrl]
          | beginPath d | endPath d | byte _ _ d =>
            rw [hinst] at ht
            obtain ⟨_, hrc⟩ := compileProgram_code_eq e q (hinst ▸ hget)
            rw [hrc]
            have ⟨hd0, hde⟩ := htarget_ok d ht
            simp [RawInst.toInst, hd0, hde, ctrl]
          | save slot d =>
            rw [hinst] at ht hs
            obtain ⟨_, hrc⟩ := compileProgram_code_eq e q (hinst ▸ hget)
            rw [hrc]
            have hne0 : slot ≠ 0 := fun h => hno0 (by simp [RawInst.SaveIn, h] at hs; exact hs)
            have hne1 : slot ≠ 1 := fun h => hno0 (by simp [RawInst.SaveIn, h] at hs; exact hs)
            have ⟨hd0, hde⟩ := htarget_ok d ht
            exact ⟨.active, by rw [ctrl]; exact write_ne hne0 hne1, by simp [hd0, hde]⟩

/-! ### Explicit Capture Groups (`g ≠ 0`) -/

private def phaseOf (inside : Bool) (s : Pairing.Phase) : Prop :=
  if inside then s = .active else s = .absent ∨ s = .complete

private def RawStep (g : Nat) (inside : Nat → Bool) (inst : RawInst) (s : Pairing.Phase) : Prop :=
  match inst with
  | .fail => True
  | .accept => Pairing.closed g s
  | .fork a b => phaseOf (inside a) s ∧ phaseOf (inside b) s
  | .beginPath d | .endPath d | .byte _ _ d => phaseOf (inside d) s
  | .save slot d => ∃ u, Pairing.write g slot s = some u ∧ phaseOf (inside d) u

private structure ExprDisc (code code' : List RawInst) (entry g : Nat)
    (inside : Nat → Bool) : Prop where
  supp : ∀ i, i < code.length ∨ code'.length ≤ i → inside i = false
  entry_out : inside entry = false
  step : ∀ i inst, code.length ≤ i → code'[i]? = some inst →
    ∀ s, phaseOf (inside i) s → RawStep g inside inst s

private theorem rawStep_congr {g lo hi exit : Nat} {ins₁ ins₂ : Nat → Bool}
    {inst : RawInst} {s : Pairing.Phase}
    (ht : inst.TargetsIn lo hi exit)
    (heq : ∀ d, (d = exit ∨ (lo ≤ d ∧ d < hi)) → ins₁ d = ins₂ d)
    (h : RawStep g ins₁ inst s) : RawStep g ins₂ inst s := by
  cases inst with
  | fail | accept => exact h
  | fork a b =>
    simp only [RawStep] at h ⊢
    rw [← heq a ht.1, ← heq b ht.2]; exact h
  | beginPath d | endPath d | byte _ _ d =>
    simp only [RawStep] at h ⊢
    rw [← heq d ht]; exact h
  | save slot d =>
    simp only [RawStep] at h ⊢
    obtain ⟨u, hw, hp⟩ := h
    exact ⟨u, hw, by rw [← heq d ht]; exact hp⟩

private theorem exprDisc_of_not_mem {code code' : List RawInst} {entry next g : Nat}
    {caps : List Nat} (hg : g ≠ 0) (hnot : g ∉ caps) (r : Region code code' entry next caps) :
    ExprDisc code code' entry g (fun _ => false) where
  supp _ _ := rfl
  entry_out := rfl
  step i inst hge hget s hs := by
    have hi : i < code'.length := (List.getElem?_eq_some_iff.mp hget).1
    have heq : code'[i]'hi = inst := Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at hget)
    have ⟨_, _, hsave⟩ := r.insts_ok i hi hge
    rw [heq] at hsave
    cases inst with
    | fail => trivial
    | accept =>
      rcases hs with rfl | rfl
      · exact hg
      · trivial
    | fork _ _ => exact ⟨hs, hs⟩
    | beginPath _ | endPath _ | byte _ _ _ => exact hs
    | save slot d =>
      have hne0 : slot ≠ 2 * g := fun h => hnot (by
        simp [RawInst.SaveIn, h, show (2 * g) / 2 = g by omega] at hsave; exact hsave)
      have hne1 : slot ≠ 2 * g + 1 := fun h => hnot (by
        simp [RawInst.SaveIn, h, show (2 * g + 1) / 2 = g by omega] at hsave; exact hsave)
      exact ⟨s, by simp [Pairing.write, hne0, hne1], hs⟩

private theorem exprDisc_chain {base code₁ code₂ : List RawInst}
    {e₁ e₂ mid next g : Nat} {caps₁ caps₂ : List Nat} {ins₁ ins₂ : Nat → Bool}
    (hnext : next < base.length)
    (r₁ : Region base code₁ e₁ next caps₁)
    (r₂ : Region code₁ code₂ e₂ mid caps₂)
    (hmid_lt : mid < code₁.length)
    (hmid_out : ins₁ mid = false)
    (d₁ : ExprDisc base code₁ e₁ g ins₁)
    (d₂ : ExprDisc code₁ code₂ e₂ g ins₂) :
    ExprDisc base code₂ e₂ g (fun i => ins₁ i || ins₂ i) where
  supp i hi := by
    rcases hi with hlt | hge
    · rw [d₁.supp i (Or.inl hlt), d₂.supp i (Or.inl (Nat.lt_of_lt_of_le hlt r₁.len_le))]; rfl
    · rw [d₁.supp i (Or.inr (Nat.le_trans r₂.len_le hge)), d₂.supp i (Or.inr hge)]; rfl
  entry_out := by
    rw [d₂.entry_out]
    rcases r₂.entry_in with rfl | ⟨h1, _⟩
    · simp [hmid_out]
    · rw [d₁.supp e₂ (Or.inr h1)]; rfl
  step i inst hge hget s hs := by
    by_cases hlt : i < code₁.length
    · rw [r₂.prefix_eq i hlt] at hget
      have hins2 : ins₂ i = false := d₂.supp i (Or.inl hlt)
      simp only [hins2, Bool.or_false] at hs
      have hst := d₁.step i inst hge hget s hs
      have heq : code₁[i]'hlt = inst := Option.some.inj (by rwa [List.getElem?_eq_getElem hlt] at hget)
      have ⟨ht, _, _⟩ := r₁.insts_ok i hlt hge
      rw [heq] at ht
      exact rawStep_congr ht (fun d hd => by
        rcases hd with rfl | ⟨_, hd2⟩
        · rw [d₂.supp d (Or.inl (Nat.lt_of_lt_of_le hnext r₁.len_le))]; simp
        · rw [d₂.supp d (Or.inl hd2)]; simp) hst
    · have hins1 : ins₁ i = false := d₁.supp i (Or.inr (by omega))
      simp only [hins1, Bool.false_or] at hs
      have hst := d₂.step i inst (by omega) hget s hs
      have hi : i < code₂.length := (List.getElem?_eq_some_iff.mp hget).1
      have heq : code₂[i]'hi = inst := Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at hget)
      have ⟨ht, _, _⟩ := r₂.insts_ok i hi (by omega)
      rw [heq] at ht
      exact rawStep_congr ht (fun d hd => by
        rcases hd with rfl | ⟨hd1, _⟩
        · rw [hmid_out]; simp
        · rw [d₁.supp d (Or.inr hd1)]; simp) hst

private theorem exprDisc_append_fork {base code : List RawInst}
    {e g a b : Nat} {ins : Nat → Bool}
    (d : ExprDisc base code e g ins)
    (ha : ins a = false) (hb : ins b = false) :
    ExprDisc base (code ++ [RawInst.fork a b]) code.length g ins where
  supp i hi := by
    rcases hi with hlt | hge
    · exact d.supp i (Or.inl hlt)
    · exact d.supp i (Or.inr (by simp at hge; omega))
  entry_out := d.supp code.length (Or.inr (Nat.le_refl _))
  step i inst hge hget s hs := by
    by_cases hlt : i < code.length
    · rw [List.getElem?_append_left hlt] at hget
      exact d.step i inst hge hget s hs
    · have hi : i < (code ++ [RawInst.fork a b]).length := (List.getElem?_eq_some_iff.mp hget).1
      have heq : i = code.length := by simp at hi; omega
      subst heq
      simp at hget; subst hget
      have hcout : ins code.length = false := d.supp code.length (Or.inr (Nat.le_refl _))
      rw [hcout] at hs
      simp only [RawStep, ha, hb]
      exact ⟨hs, hs⟩

private theorem compileOptional_disc
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat} {g : Nat}
    (hreg : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (hdisc : ∀ code next, next < code.length →
      ∃ ins, ExprDisc code (step code next).1 (step code next).2 g ins)
    (code : List RawInst) (cont count : Nat) (greedy : Bool) (hcont : cont < code.length) :
    ∃ ins, ExprDisc code (compileOptional step code cont count greedy).1
      (compileOptional step code cont count greedy).2 g ins := by
  induction count generalizing code cont with
  | zero =>
    simp only [compileOptional]
    exact ⟨fun _ => false, ⟨fun _ _ => rfl, rfl, fun i _ hge hget => by
      rw [List.getElem?_eq_none hge] at hget; simp at hget⟩⟩
  | succ k ih =>
    simp only [compileOptional]
    cases h1 : step code cont with
    | mk code₁ body =>
      have r1 := hreg code cont; rw [h1] at r1; dsimp only at r1
      obtain ⟨ins₁, d₁⟩ := hdisc code cont hcont
      rw [h1] at d₁; dsimp only at d₁
      have hcont_out : ins₁ cont = false := d₁.supp cont (Or.inl hcont)
      have hfork_t : (makeFork greedy body cont).TargetsIn code.length (code₁.length + 1) cont := by
        have hb : body = cont ∨ (code.length ≤ body ∧ body < code₁.length + 1) := by
          rcases r1.entry_in with rfl | ⟨a, b⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨a, by omega⟩
        cases greedy <;> simp only [makeFork, RawInst.TargetsIn]
        · exact ⟨Or.inl rfl, hb⟩
        · exact ⟨hb, Or.inl rfl⟩
      have r2 := region_append_inst r1 hfork_t (by cases greedy <;> trivial) (by cases greedy <;> trivial)
      have d2 : ExprDisc code (code₁ ++ [makeFork greedy body cont]) code₁.length g ins₁ := by
        cases greedy <;> simp only [makeFork]
        · exact exprDisc_append_fork d₁ hcont_out d₁.entry_out
        · exact exprDisc_append_fork d₁ d₁.entry_out hcont_out
      obtain ⟨ins₂, d3⟩ := ih (code₁ ++ [makeFork greedy body cont]) code₁.length (by simp)
      exact ⟨fun i => ins₁ i || ins₂ i,
        exprDisc_chain hcont r2 (compileOptional_region_aux hreg _ _ k greedy)
          (by simp) d2.entry_out d2 d3⟩

private theorem compileMandatory_disc
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat} {g : Nat}
    (hreg : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (hdisc : ∀ code next, next < code.length →
      ∃ ins, ExprDisc code (step code next).1 (step code next).2 g ins)
    (code : List RawInst) (cont count : Nat) (hcont : cont < code.length) :
    ∃ ins, ExprDisc code (compileMandatory step code cont count).1
      (compileMandatory step code cont count).2 g ins := by
  induction count generalizing code cont with
  | zero =>
    simp only [compileMandatory]
    exact ⟨fun _ => false, ⟨fun _ _ => rfl, rfl, fun i _ hge hget => by
      rw [List.getElem?_eq_none hge] at hget; simp at hget⟩⟩
  | succ k ih =>
    simp only [compileMandatory]
    cases h1 : step code cont with
    | mk code₁ c₁ =>
      have r1 := hreg code cont; rw [h1] at r1; dsimp only at r1
      obtain ⟨ins₁, d₁⟩ := hdisc code cont hcont
      rw [h1] at d₁; dsimp only at d₁
      have hc₁_lt : c₁ < code₁.length := by
        rcases r1.entry_in with rfl | ⟨_, h2⟩
        · exact Nat.lt_of_lt_of_le hcont r1.len_le
        · exact h2
      obtain ⟨ins₂, d₂⟩ := ih code₁ c₁ hc₁_lt
      exact ⟨fun i => ins₁ i || ins₂ i,
        exprDisc_chain hcont r1 (compileMandatory_region_aux hreg code₁ c₁ k)
          hc₁_lt d₁.entry_out d₁ d₂⟩

private theorem compileExpr_disc {g : Nat} (hg : g ≠ 0) (e : CoreExpr) (hwn : e.WellNested)
    (code : List RawInst) (next : Nat) (hnext : next < code.length) :
    ∃ ins, ExprDisc code (compileExpr code e next).1 (compileExpr code e next).2 g ins := by
  induction e generalizing code next with
  | empty | fail | class_ _ | start | end_ =>
    exact ⟨fun _ => false, exprDisc_of_not_mem hg (by simp [CoreExpr.captures])
      (compileExpr_region code _ next)⟩
  | capture group sub ih =>
    simp only [CoreExpr.WellNested] at hwn
    simp only [compileExpr]
    cases h1 : compileExpr (code ++ [RawInst.save (2 * group + 1) next]) sub code.length with
    | mk code₂ bodyPc =>
      have r1 := compileExpr_region (code ++ [RawInst.save (2 * group + 1) next]) sub code.length
      rw [h1] at r1; dsimp only at r1
      have hlen₂ : code.length + 1 ≤ code₂.length := by simpa using r1.len_le
      have hbody_in : code.length ≤ bodyPc ∧ bodyPc < code₂.length := by
        rcases r1.entry_in with rfl | ⟨a, b⟩
        · exact ⟨Nat.le_refl _, by omega⟩
        · simp at a; exact ⟨by omega, b⟩
      by_cases heqg : group = g
      · subst heqg
        let ins : Nat → Bool := fun i => decide (code.length ≤ i ∧ i < code₂.length)
        refine ⟨ins, ⟨?_, ?_, ?_⟩⟩
        · intro i hi
          simp only [ins, decide_eq_false_iff_not]
          simp at hi; omega
        · simp [ins]
        · intro i inst hge hget s hs
          have hi : i < (code₂ ++ [RawInst.save (2 * group) bodyPc]).length :=
            (List.getElem?_eq_some_iff.mp hget).1
          by_cases hopen : i = code₂.length
          · subst hopen
            simp at hget; subst hget
            have hout : ins code₂.length = false := by simp [ins]
            rw [hout] at hs
            refine ⟨.active, by simp [Pairing.write], ?_⟩
            have hbin : ins bodyPc = true := by simp [ins, hbody_in.1, hbody_in.2]
            simp [hbin, phaseOf]
          · have hlt₂ : i < code₂.length := by simp at hi; omega
            rw [List.getElem?_append_left hlt₂] at hget
            have hin : ins i = true := by simp [ins, hge, hlt₂]
            rw [hin] at hs
            simp only [phaseOf, ↓reduceIte] at hs
            by_cases hend : i = code.length
            · subst hend
              rw [r1.prefix_eq code.length (by simp)] at hget
              simp at hget; subst hget
              have hnout : ins next = false := by simp [ins]; omega
              exact ⟨.complete, by simp [Pairing.write, hs], by simp [hnout, phaseOf]⟩
            · have heq : code₂[i]'hlt₂ = inst :=
                Option.some.inj (by rwa [List.getElem?_eq_getElem hlt₂] at hget)
              have ⟨ht, _, hsave⟩ := r1.insts_ok i hlt₂ (by simp; omega)
              rw [heq] at ht hsave
              have htarget_in : ∀ d, (d = code.length ∨
                  ((code ++ [RawInst.save (2 * group + 1) next]).length ≤ d ∧ d < code₂.length)) →
                  ins d = true := fun d hd => by
                simp only [ins, decide_eq_true_eq]
                rcases hd with rfl | ⟨a, b⟩
                · exact ⟨Nat.le_refl _, by omega⟩
                · simp at a; omega
              cases inst with
              | fail => trivial
              | accept =>
                have hna := compileExpr_no_accept (code ++ [RawInst.save (2 * group + 1) next]) sub code.length
                rw [h1] at hna; dsimp only at hna
                exact False.elim (hna i (by simp; omega) hget)
              | fork a b =>
                simp [RawStep, htarget_in a ht.1, htarget_in b ht.2, phaseOf, hs]
              | beginPath d | endPath d | byte _ _ d =>
                simp [RawStep, htarget_in d ht, phaseOf, hs]
              | save slot d =>
                have hne0 : slot ≠ 2 * group := fun h => hwn.2.1 (by
                  simp [RawInst.SaveIn, h, show (2 * group) / 2 = group by omega] at hsave; exact hsave)
                have hne1 : slot ≠ 2 * group + 1 := fun h => hwn.2.1 (by
                  simp [RawInst.SaveIn, h, show (2 * group + 1) / 2 = group by omega] at hsave; exact hsave)
                exact ⟨.active, by simp [Pairing.write, hne0, hne1, hs],
                  by simp [htarget_in d ht, phaseOf]⟩
      · obtain ⟨ins, dsub⟩ := ih hwn.2.2 (code ++ [RawInst.save (2 * group + 1) next]) code.length (by simp)
        rw [h1] at dsub; dsimp only at dsub
        refine ⟨ins, ⟨?_, ?_, ?_⟩⟩
        · intro i hi
          rcases hi with hlt | hge
          · exact dsub.supp i (Or.inl (by simp; omega))
          · exact dsub.supp i (Or.inr (by simp at hge; omega))
        · exact dsub.supp code₂.length (Or.inr (Nat.le_refl _))
        · intro i inst hge hget s hs
          have hi : i < (code₂ ++ [RawInst.save (2 * group) bodyPc]).length :=
            (List.getElem?_eq_some_iff.mp hget).1
          have hne0 : 2 * group ≠ 2 * g := by omega
          have hne1 : 2 * group ≠ 2 * g + 1 := by omega
          have hne2 : 2 * group + 1 ≠ 2 * g := by omega
          have hne3 : 2 * group + 1 ≠ 2 * g + 1 := by omega
          by_cases hopen : i = code₂.length
          · subst hopen
            simp at hget; subst hget
            have hout : ins code₂.length = false := dsub.supp code₂.length (Or.inr (Nat.le_refl _))
            rw [hout] at hs
            exact ⟨s, write_ne hne0 hne1, by rw [dsub.entry_out]; exact hs⟩
          · have hlt₂ : i < code₂.length := by simp at hi; omega
            rw [List.getElem?_append_left hlt₂] at hget
            by_cases hend : i = code.length
            · subst hend
              rw [r1.prefix_eq code.length (by simp)] at hget
              simp at hget; subst hget
              have hout : ins code.length = false := dsub.supp code.length (Or.inl (by simp))
              have hnout : ins next = false := dsub.supp next (Or.inl (by simp; omega))
              rw [hout] at hs
              exact ⟨s, write_ne hne2 hne3, by rw [hnout]; exact hs⟩
            · exact dsub.step i inst (by simp; omega) hget s hs
  | concat a b iha ihb =>
    simp only [CoreExpr.WellNested] at hwn
    simp only [compileExpr]
    cases hb : compileExpr code b next with
    | mk code₁ bPc =>
      have rb := compileExpr_region code b next; rw [hb] at rb; dsimp only at rb
      have ra := compileExpr_region code₁ a bPc
      obtain ⟨insb, db⟩ := ihb hwn.2 code next hnext; rw [hb] at db; dsimp only at db
      have hb_lt : bPc < code₁.length := by
        rcases rb.entry_in with rfl | ⟨_, h2⟩
        · exact Nat.lt_of_lt_of_le hnext rb.len_le
        · exact h2
      obtain ⟨insa, da⟩ := iha hwn.1 code₁ bPc hb_lt
      exact ⟨fun i => insb i || insa i,
        exprDisc_chain hnext rb ra hb_lt db.entry_out db da⟩
  | alt a b iha ihb =>
    simp only [CoreExpr.WellNested] at hwn
    simp only [compileExpr]
    cases ha : compileExpr code a next with
    | mk code₁ aPc =>
      cases hb : compileExpr code₁ b next with
      | mk code₂ bPc =>
        have ra := compileExpr_region code a next; rw [ha] at ra; dsimp only at ra
        have rb := compileExpr_region code₁ b next; rw [hb] at rb; dsimp only at rb
        obtain ⟨insa, da⟩ := iha hwn.1 code next hnext; rw [ha] at da; dsimp only at da
        have hnext1 : next < code₁.length := Nat.lt_of_lt_of_le hnext ra.len_le
        obtain ⟨insb, db⟩ := ihb hwn.2 code₁ next hnext1; rw [hb] at db; dsimp only at db
        have d12 := exprDisc_chain hnext ra rb hnext1 (da.supp next (Or.inl hnext)) da db
        have ha_out : (insa aPc || insb aPc) = false := by
          rw [da.entry_out]
          have ha_lt : aPc < code₁.length := by
            rcases ra.entry_in with rfl | ⟨_, h2⟩
            · exact hnext1
            · exact h2
          rw [db.supp aPc (Or.inl ha_lt)]; rfl
        exact ⟨fun i => insa i || insb i, exprDisc_append_fork d12 ha_out d12.entry_out⟩
  | repeat_ sub min max greedy ih =>
    simp only [CoreExpr.WellNested] at hwn
    simp only [compileExpr]
    have hreg : ∀ c n, Region c (compileExpr c sub n).1 (compileExpr c sub n).2 n sub.captures :=
      fun c n => compileExpr_region c sub n
    cases max with
    | some hi =>
      by_cases hbad : hi < min
      · simp only [hbad, ↓reduceIte]
        exact ⟨fun _ => false, ⟨fun _ _ => rfl, rfl, fun i inst hge hget _ _ => by
          have hi' := (List.getElem?_eq_some_iff.mp hget).1
          have heq : i = code.length := by simp at hi'; omega
          subst heq; simp at hget; subst hget; trivial⟩⟩
      · simp only [hbad, ↓reduceIte]
        cases hopt : compileOptional (compileExpr · sub ·) code next (hi - min) greedy with
        | mk code₁ optPc =>
          have ropt := compileOptional_region_aux hreg code next (hi - min) greedy
          rw [hopt] at ropt; dsimp only at ropt
          obtain ⟨ins₁, d₁⟩ := compileOptional_disc hreg (fun c n hn => ih hwn c n hn)
            code next (hi - min) greedy hnext
          rw [hopt] at d₁; dsimp only at d₁
          have hopt_lt : optPc < code₁.length := by
            rcases ropt.entry_in with rfl | ⟨_, h2⟩
            · exact Nat.lt_of_lt_of_le hnext ropt.len_le
            · exact h2
          obtain ⟨ins₂, d₂⟩ := compileMandatory_disc hreg (fun c n hn => ih hwn c n hn)
            code₁ optPc min hopt_lt
          exact ⟨fun i => ins₁ i || ins₂ i,
            exprDisc_chain hnext ropt (compileMandatory_region_aux hreg code₁ optPc min)
              hopt_lt d₁.entry_out d₁ d₂⟩
    | none =>
      cases hsub : compileExpr (code ++ [RawInst.fail]) sub code.length with
      | mk code₂ bodyPc =>
        have rsub := compileExpr_region (code ++ [RawInst.fail]) sub code.length
        rw [hsub] at rsub; dsimp only at rsub
        obtain ⟨ins, dsub⟩ := ih hwn (code ++ [RawInst.fail]) code.length (by simp)
        rw [hsub] at dsub; dsimp only at dsub
        have hlen₂ : code.length + 1 ≤ code₂.length := by simpa using rsub.len_le
        have hbody_in : code.length ≤ bodyPc ∧ bodyPc < code₂.length := by
          rcases rsub.entry_in with rfl | ⟨a, b⟩
          · exact ⟨Nat.le_refl _, by omega⟩
          · simp at a; exact ⟨by omega, b⟩
        let code₃ := code₂.set code.length (makeFork greedy bodyPc next)
        have hlen₃ : code₃.length = code₂.length := List.length_set
        have hfork_t : (makeFork greedy bodyPc next).TargetsIn code.length code₃.length next := by
          have hb : bodyPc = next ∨ (code.length ≤ bodyPc ∧ bodyPc < code₃.length) :=
            Or.inr ⟨hbody_in.1, by omega⟩
          cases greedy <;> simp only [makeFork, RawInst.TargetsIn]
          · exact ⟨Or.inl rfl, hb⟩
          · exact ⟨hb, Or.inl rfl⟩
        have r3 : Region code code₃ bodyPc next sub.captures := by
          refine ⟨by omega, ?_, Or.inr ⟨hbody_in.1, by omega⟩, ?_⟩
          · intro i hi
            rw [List.getElem?_set_ne (by omega), rsub.prefix_eq i (by simp; omega)]
            exact List.getElem?_append_left hi
          · intro i hi hge
            by_cases heq : i = code.length
            · subst heq
              have hget : code₃[code.length]'hi = makeFork greedy bodyPc next := by simp [code₃]
              rw [hget]
              exact ⟨hfork_t, by cases greedy <;> trivial, by cases greedy <;> trivial⟩
            · have hlt₂ : i < code₂.length := by omega
              have hget : code₃[i]'hi = code₂[i]'hlt₂ := List.getElem_set_ne (by omega) hi
              rw [hget]
              have ⟨t, vb, vs⟩ := rsub.insts_ok i hlt₂ (by simp; omega)
              have t' : (code₂[i]'hlt₂).TargetsIn code.length code₃.length next :=
                (t.mono (by simp : code.length ≤ (code ++ [RawInst.fail]).length)
                  (by omega : code₂.length ≤ code₃.length)).redirect
                  (Or.inr ⟨Nat.le_refl _, by omega⟩)
              exact ⟨t', vb, vs⟩
        have hnext_out : ins next = false := dsub.supp next (Or.inl (by simp; omega))
        have d3 : ExprDisc code code₃ bodyPc g ins := by
          refine ⟨fun i hi => dsub.supp i (by rcases hi with h | h; exact Or.inl (by simp; omega); exact Or.inr (by omega)),
            dsub.entry_out, fun i inst hge hget s hs => ?_⟩
          by_cases heq : i = code.length
          · subst heq
            rw [List.getElem?_set_self (by omega)] at hget
            cases hget
            have hplus_out : ins code.length = false := dsub.supp code.length (Or.inl (by simp))
            rw [hplus_out] at hs
            cases greedy <;> simp [makeFork, RawStep, dsub.entry_out, hnext_out, hs]
          · rw [List.getElem?_set_ne (by omega)] at hget
            exact dsub.step i inst (by simp; omega) hget s hs
        cases hmin : (min == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨ins₂, d₂⟩ := compileMandatory_disc hreg (fun c n hn => ih hwn c n hn)
            code₃ bodyPc (min - 1) (by omega)
          exact ⟨fun i => ins i || ins₂ i,
            exprDisc_chain hnext r3 (compileMandatory_region_aux hreg code₃ bodyPc (min - 1))
              (by omega) d3.entry_out d3 d₂⟩
        · simp only [↓reduceIte]
          refine ⟨ins, ?_⟩
          cases greedy <;> simp only [makeFork]
          · exact exprDisc_append_fork d3 hnext_out d3.entry_out
          · exact exprDisc_append_fork d3 d3.entry_out hnext_out

/-- Every explicit capture group `g ≠ 0` satisfies `TDFA.Pairing.Discipline`
    for every well-nested `CoreExpr`. -/
theorem compile_paired_pos {e : CoreExpr} (hwn : e.WellNested) {g : Nat} (hg : g ≠ 0) :
    Nonempty (Pairing.Discipline (compileProgram e) g) := by
  have hwf := compileRaw_wf e
  obtain ⟨ins, disc⟩ := compileExpr_disc hg e hwn [RawInst.accept, RawInst.save 1 0] 1 (by simp)
  cases h1 : compileExpr [RawInst.accept, RawInst.save 1 0] e 1 with
  | mk code₁ body =>
    rw [h1] at disc; dsimp only at disc
    have hreg := compileExpr_region [RawInst.accept, RawInst.save 1 0] e 1
    rw [h1] at hreg; dsimp only at hreg
    have hraw : compileRaw e = (code₁ ++ [RawInst.save 0 body], code₁.length) := by
      simp [compileRaw, h1]
    have hlen₁ : 2 ≤ code₁.length := hreg.len_le
    have hent : (compileProgram e).entry.val = code₁.length := by simp [compileProgram, hraw]
    refine ⟨{
      allows := fun q s => phaseOf (ins q.val) s
      init := by
        rw [hent, disc.supp code₁.length (Or.inr (Nat.le_refl _))]
        exact Or.inl rfl
      localStep := fun q s ctrl => ?_
    }⟩
    have hq_lt : q.val < code₁.length + 1 := by
      have := q.isLt; simpa [compileProgram, hraw] using this
    have hne0 : 0 ≠ 2 * g := by omega
    have hne01 : 0 ≠ 2 * g + 1 := by omega
    have hne1 : 1 ≠ 2 * g := by omega
    have hne11 : 1 ≠ 2 * g + 1 := by omega
    by_cases hq0 : q.val = 0
    · have hget : (compileRaw e).1[q.val]? = some RawInst.accept := by rw [hq0]; exact hwf.2.2.1
      obtain ⟨_, hrc⟩ := compileProgram_code_eq e q hget
      rw [hrc]
      rw [hq0, disc.supp 0 (Or.inl (by simp))] at ctrl
      rcases ctrl with rfl | rfl
      · exact hg
      · trivial
    · by_cases hq1 : q.val = 1
      · have hget : (compileRaw e).1[q.val]? = some (RawInst.save 1 0) := by rw [hq1]; exact hwf.2.2.2.1
        obtain ⟨_, hrc⟩ := compileProgram_code_eq e q hget
        rw [hrc]
        rw [hq1, disc.supp 1 (Or.inl (by simp))] at ctrl
        exact ⟨s, write_ne hne1 hne11,
          by rw [disc.supp 0 (Or.inl (by simp))]; exact ctrl⟩
      · by_cases hqe : q.val = code₁.length
        · have hget : (compileRaw e).1[q.val]? = some (RawInst.save 0 body) := by simp [hraw, hqe]
          obtain ⟨_, hrc⟩ := compileProgram_code_eq e q hget
          rw [hrc]
          rw [hqe, disc.supp code₁.length (Or.inr (Nat.le_refl _))] at ctrl
          exact ⟨s, write_ne hne0 hne01,
            by rw [disc.entry_out]; exact ctrl⟩
        · have hq_lt1 : q.val < code₁.length := by omega
          have hget1 : code₁[q.val]? = some (code₁[q.val]'hq_lt1) := List.getElem?_eq_getElem hq_lt1
          have hget : (compileRaw e).1[q.val]? = some (code₁[q.val]'hq_lt1) := by
            simp only [hraw, List.getElem?_append_left hq_lt1, hget1]
          have hst := disc.step q.val (code₁[q.val]'hq_lt1) (by simp; omega) hget1 s ctrl
          generalize code₁[q.val]'hq_lt1 = inst at hst hget
          obtain ⟨_, hrc⟩ := compileProgram_code_eq e q hget
          rw [hrc]
          cases inst <;> exact hst

/-- Every well-nested `CoreExpr` satisfies `TDFA.Pairing.Discipline` for every group `g`. -/
theorem compile_paired {e : CoreExpr} (hwn : e.WellNested) (g : Nat) :
    Nonempty (Pairing.Discipline (compileProgram e) g) := by
  by_cases hg : g = 0
  · subst hg; exact compile_paired_zero hwn
  · exact compile_paired_pos hwn hg

/-- Every well-nested `CoreExpr` satisfies `TDFA.Pairing.Numbered` for any list
    of requested capture groups `gs`. -/
theorem compile_numbered {e : CoreExpr} (hwn : e.WellNested) (gs : List Nat) :
    Pairing.Numbered (compileProgram e) gs :=
  fun g _ => compile_paired hwn g

/-! ## 3. Start-Anchoring (`TDFA.Anchor.Anchored`) -/

private def RawSilent (code : List RawInst) (lo hi q : Nat) : Prop :=
  ∃ dead : Nat → Prop, dead q ∧ (∀ i, dead i → lo ≤ i ∧ i < hi) ∧
    (∀ i, dead i →
      match code[i]? with
      | some .fail | some (.beginPath _) => True
      | some (.save _ d) => dead d
      | some (.fork a b) => dead a ∧ dead b
      | _ => False)

private theorem rawSilent_extend {code code' : List RawInst} {lo hi hi' q : Nat}
    (hs : RawSilent code lo hi q) (hhi : hi ≤ hi')
    (hpre : ∀ i < hi, code'[i]? = code[i]?) :
    RawSilent code' lo hi' q := by
  obtain ⟨dead, here, hbd, hcl⟩ := hs
  refine ⟨dead, here, fun i hd => ⟨(hbd i hd).1, Nat.lt_of_lt_of_le (hbd i hd).2 hhi⟩,
    fun i hd => ?_⟩
  rw [hpre i (hbd i hd).2]
  exact hcl i hd

private theorem rawSilent_weaken_lo {code : List RawInst} {lo lo' hi q : Nat}
    (hs : RawSilent code lo hi q) (hlo : lo' ≤ lo) :
    RawSilent code lo' hi q := by
  obtain ⟨dead, here, hbd, hcl⟩ := hs
  exact ⟨dead, here, fun i hd => ⟨Nat.le_trans hlo (hbd i hd).1, (hbd i hd).2⟩, hcl⟩

private theorem compileMandatory_silent
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat}
    (hreg : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (hsil : ∀ code next, RawSilent (step code next).1 code.length (step code next).1.length
      (step code next).2)
    (code : List RawInst) (cont : Nat) (k : Nat) :
    let res := compileMandatory step code cont (k + 1)
    RawSilent res.1 code.length res.1.length res.2 := by
  induction k generalizing code cont with
  | zero =>
    simp only [compileMandatory]
    exact hsil code cont
  | succ m ih =>
    simp only [compileMandatory]
    cases h1 : step code cont with
    | mk code₁ c₁ =>
      have r1 := hreg code cont; rw [h1] at r1; dsimp only at r1
      exact rawSilent_weaken_lo (ih code₁ c₁) r1.len_le

private theorem compileExpr_silent (e : CoreExpr) (ha : isAnchored e = true)
    (code : List RawInst) (next : Nat) :
    RawSilent (compileExpr code e next).1 code.length (compileExpr code e next).1.length
      (compileExpr code e next).2 := by
  induction e generalizing code next with
  | start =>
    simp only [compileExpr]
    refine ⟨(· = code.length), rfl, fun i hi => by subst hi; simp, fun i hi => ?_⟩
    subst hi; simp
  | capture group sub ih =>
    simp only [isAnchored] at ha
    simp only [compileExpr]
    cases h1 : compileExpr (code ++ [RawInst.save (2 * group + 1) next]) sub code.length with
    | mk code₂ bodyPc =>
      have hs := ih ha (code ++ [RawInst.save (2 * group + 1) next]) code.length
      rw [h1] at hs; dsimp only at hs
      obtain ⟨dead, here, hbd, hcl⟩ := hs
      refine ⟨fun i => i = code₂.length ∨ dead i, Or.inl rfl, ?_, ?_⟩
      · rintro i (rfl | hd)
        · have r1 := compileExpr_region (code ++ [RawInst.save (2 * group + 1) next]) sub code.length
          rw [h1] at r1; dsimp only at r1
          have := r1.len_le; simp at this ⊢; omega
        · have ⟨a, b⟩ := hbd i hd; simp at a ⊢; omega
      · rintro i (rfl | hd)
        · simp [here]
        · have ⟨_, hlt⟩ := hbd i hd
          rw [List.getElem?_append_left hlt]
          have hc := hcl i hd
          cases hget : code₂[i]? with
          | none => rw [hget] at hc; exact False.elim hc
          | some inst =>
            rw [hget] at hc
            cases inst with
            | fail | beginPath _ => trivial
            | fork _ _ => exact ⟨Or.inr hc.1, Or.inr hc.2⟩
            | save _ _ => exact Or.inr hc
            | accept | endPath _ | byte _ _ _ => exact False.elim hc
  | concat a b iha _ =>
    simp only [isAnchored] at ha
    simp only [compileExpr]
    cases hb : compileExpr code b next with
    | mk code₁ bPc =>
      have rb := compileExpr_region code b next; rw [hb] at rb; dsimp only at rb
      exact rawSilent_weaken_lo (iha ha code₁ bPc) rb.len_le
  | alt a b iha ihb =>
    simp only [isAnchored, Bool.and_eq_true] at ha
    simp only [compileExpr]
    cases hca : compileExpr code a next with
    | mk code₁ aPc =>
      cases hcb : compileExpr code₁ b next with
      | mk code₂ bPc =>
        have ra := compileExpr_region code a next; rw [hca] at ra; dsimp only at ra
        have rb := compileExpr_region code₁ b next; rw [hcb] at rb; dsimp only at rb
        have hsa := iha ha.1 code next; rw [hca] at hsa; dsimp only at hsa
        have hsb := ihb ha.2 code₁ next; rw [hcb] at hsb; dsimp only at hsb
        obtain ⟨da, ha_here, ha_bd, ha_cl⟩ :=
          rawSilent_extend (code' := code₂ ++ [RawInst.fork aPc bPc])
            (hi' := (code₂ ++ [RawInst.fork aPc bPc]).length) hsa
            (by have := rb.len_le; simp; omega)
            (fun i hi => by
              rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi rb.len_le)]
              exact rb.prefix_eq i hi)
        obtain ⟨db, hb_here, hb_bd, hb_cl⟩ :=
          rawSilent_weaken_lo
            (rawSilent_extend (code' := code₂ ++ [RawInst.fork aPc bPc])
              (hi' := (code₂ ++ [RawInst.fork aPc bPc]).length) hsb
              (by simp) (fun i hi => List.getElem?_append_left hi))
            ra.len_le
        refine ⟨fun i => i = code₂.length ∨ da i ∨ db i, Or.inl rfl, ?_, ?_⟩
        · rintro i (rfl | h1 | h2)
          · have := Nat.le_trans ra.len_le rb.len_le; simp; omega
          · exact ha_bd i h1
          · exact hb_bd i h2
        · rintro i (rfl | h1 | h2)
          · simp [ha_here, hb_here]
          · have hc := ha_cl i h1
            cases hget : (code₂ ++ [RawInst.fork aPc bPc])[i]? with
            | none => rw [hget] at hc; exact False.elim hc
            | some inst =>
              rw [hget] at hc
              cases inst with
              | fail | beginPath _ => trivial
              | fork _ _ => exact ⟨Or.inr (Or.inl hc.1), Or.inr (Or.inl hc.2)⟩
              | save _ _ => exact Or.inr (Or.inl hc)
              | accept | endPath _ | byte _ _ _ => exact False.elim hc
          · have hc := hb_cl i h2
            cases hget : (code₂ ++ [RawInst.fork aPc bPc])[i]? with
            | none => rw [hget] at hc; exact False.elim hc
            | some inst =>
              rw [hget] at hc
              cases inst with
              | fail | beginPath _ => trivial
              | fork _ _ => exact ⟨Or.inr (Or.inr hc.1), Or.inr (Or.inr hc.2)⟩
              | save _ _ => exact Or.inr (Or.inr hc)
              | accept | endPath _ | byte _ _ _ => exact False.elim hc
  | repeat_ sub min max greedy ih =>
    simp only [isAnchored, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨hmin_pos, ha_sub⟩ := ha
    simp only [compileExpr]
    have hreg : ∀ c n, Region c (compileExpr c sub n).1 (compileExpr c sub n).2 n sub.captures :=
      fun c n => compileExpr_region c sub n
    cases max with
    | some hi =>
      by_cases hbad : hi < min
      · simp only [hbad, ↓reduceIte]
        refine ⟨(· = code.length), rfl, fun i hi' => by subst hi'; simp, fun i hi' => ?_⟩
        subst hi'; simp
      · simp only [hbad, ↓reduceIte]
        cases hopt : compileOptional (compileExpr · sub ·) code next (hi - min) greedy with
        | mk code₁ optPc =>
          have ropt := compileOptional_region_aux hreg code next (hi - min) greedy
          rw [hopt] at ropt; dsimp only at ropt
          obtain ⟨k, rfl⟩ : ∃ k, min = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          exact rawSilent_weaken_lo (compileMandatory_silent hreg (ih ha_sub) code₁ optPc k) ropt.len_le
    | none =>
      cases hsub : compileExpr (code ++ [RawInst.fail]) sub code.length with
      | mk code₂ bodyPc =>
        have hmin0 : (min == 0) = false := by simp; omega
        simp only [hmin0, Bool.false_eq_true, ↓reduceIte]
        have hs := ih ha_sub (code ++ [RawInst.fail]) code.length
        rw [hsub] at hs; dsimp only at hs
        obtain ⟨dead, here, hbd, hcl⟩ := hs
        let code₃ := code₂.set code.length (makeFork greedy bodyPc next)
        have hs3 : RawSilent code₃ code.length code₃.length bodyPc := by
          refine ⟨dead, here, fun i hd => ?_, fun i hd => ?_⟩
          · have ⟨a, b⟩ := hbd i hd
            simp [code₃] at a ⊢; omega
          · have ⟨a, _⟩ := hbd i hd
            simp at a
            rw [List.getElem?_set_ne (by omega)]
            exact hcl i hd
        cases hrem : min - 1 with
        | zero =>
          simp only [compileMandatory]
          exact hs3
        | succ k =>
          have rsub := compileExpr_region (code ++ [RawInst.fail]) sub code.length
          rw [hsub] at rsub; dsimp only at rsub
          have hlen3 : code.length ≤ code₃.length := by
            have := rsub.len_le; simp [code₃] at this ⊢; omega
          exact rawSilent_weaken_lo (compileMandatory_silent hreg (ih ha_sub) code₃ bodyPc k) hlen3
  | empty | fail | class_ _ | end_ => simp [isAnchored] at ha

/-- Whenever `Contract.Pattern.isAnchored e = true`, the compiled program is
    start-anchored (`TDFA.Anchor.Anchored`), justifying skipping unanchored
    restarts away from position `0`. -/
theorem compile_anchored {e : CoreExpr} (ha : isAnchored e = true) :
    Anchor.Anchored (compileProgram e) := by
  rw [← Anchor.exact_condition (slots := (Fin.elim0 : Fin 0 → Nat))]
  intro look
  have hs := compileExpr_silent e ha [RawInst.accept, RawInst.save 1 0] 1
  cases h1 : compileExpr [RawInst.accept, RawInst.save 1 0] e 1 with
  | mk code₁ body =>
    rw [h1] at hs; dsimp only at hs
    obtain ⟨dead, here, hbd, hcl⟩ := hs
    have hraw : compileRaw e = (code₁ ++ [RawInst.save 0 body], code₁.length) := by
      simp [compileRaw, h1]
    have hent : (compileProgram e).entry.val = code₁.length := by simp [compileProgram, hraw]
    refine ⟨fun q => q.val = code₁.length ∨ dead q.val, Or.inl hent, ?_⟩
    rintro q (hqe | hqd)
    · have hget : (compileRaw e).1[q.val]? = some (RawInst.save 0 body) := by simp [hraw, hqe]
      obtain ⟨_, hrc⟩ := compileProgram_code_eq e q hget
      rw [Ordered.selected, hrc]
      exact Or.inr here
    · have ⟨_, hlt1⟩ := hbd q.val hqd
      have hc := hcl q.val hqd
      have hget1 : code₁[q.val]? = some (code₁[q.val]'hlt1) := List.getElem?_eq_getElem hlt1
      have hget : (compileRaw e).1[q.val]? = some (code₁[q.val]'hlt1) := by
        simp only [hraw, List.getElem?_append_left hlt1, hget1]
      rw [hget1] at hc
      generalize code₁[q.val]'hlt1 = inst at hc hget
      obtain ⟨_, hrc⟩ := compileProgram_code_eq e q hget
      rw [Ordered.selected, hrc]
      cases inst with
      | fail | beginPath _ => trivial
      | save _ _ => exact Or.inr hc
      | fork _ _ => exact ⟨Or.inr hc.1, Or.inr hc.2⟩
      | accept | endPath _ | byte _ _ _ => exact False.elim hc

#print axioms compile_paired_zero
#print axioms compile_paired_pos
#print axioms compile_paired
#print axioms compile_numbered
#print axioms compile_anchored
end GateStudy.PatternPairing
