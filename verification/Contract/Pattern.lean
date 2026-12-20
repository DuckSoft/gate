import Contract.Compiler
import Contract.Template

/-!
# Independent Specification of `CoreExpr` and 7-Instruction Bytecode (Step 6b-ii)

Pure, Rust-independent specification of Gate's unified regex intermediate
representation (`CoreExpr`) and its lowering to `Spec.Regex.Program`.

Both `gate-codegen/src/automaton.rs` (recognition NFA) and
`gate-codegen/src/tagged/search.rs` (ordered capture tracker) lower from
`regex_ir::CoreExpr`, eliminating opaque external `regex_automata::NFA` states
from production search.

This Tier-1 module has zero `TDFA` or Aeneas dependencies and is checked
independently by `leanchecker -v` in `decision-contract`. Downstream modules:
- `verification/aeneas/Frontend/PatternSemantics.lean` proves `TDFA.Pairing`,
  `TDFA.Anchor`, and recognition equivalence against `automaton.rs`.
- `verification/aeneas/Frontend/LoweringProof.lean` connects the Aeneas-extracted
  `gate_codegen::regex_ir::{compile_program, is_always_start_anchored}` to
  `compileProgram` and `isAnchored` here.
-/

namespace GateStudy.Contract.Pattern
open GateStudy.Spec

/-! ## 1. Core Regular-Expression IR -/

/-- Binary core regex IR over ASCII canonical paths (bytes `0..128`), matching
    `gate_codegen::regex_ir::CoreExpr` constructor-for-constructor. -/
inductive CoreExpr where
  | empty
  | fail
  | class_ (mask : Nat)
  | start
  | end_
  | capture (group : Nat) (sub : CoreExpr)
  | concat (a b : CoreExpr)
  | alt (a b : CoreExpr)
  | repeat_ (sub : CoreExpr) (min : Nat) (max : Option Nat) (greedy : Bool)
  deriving DecidableEq, Repr

/-- Capture group numbers appearing anywhere in `e`. -/
def CoreExpr.captures : CoreExpr → List Nat
  | .capture g sub => g :: sub.captures
  | .concat a b | .alt a b => a.captures ++ b.captures
  | .repeat_ sub _ _ _ => sub.captures
  | _ => []

/-- A `CoreExpr` is well-nested when capture group `0` (reserved for the whole
    match) never appears explicitly and no capture group contains itself. -/
def CoreExpr.WellNested : CoreExpr → Prop
  | .capture g sub => g ≠ 0 ∧ g ∉ sub.captures ∧ sub.WellNested
  | .concat a b | .alt a b => a.WellNested ∧ b.WellNested
  | .repeat_ sub _ _ _ => sub.WellNested
  | _ => True

/-- Sound syntactic check that every accepting walk must pass `start` before
    consuming any byte or accepting, matching `regex_ir::is_always_start_anchored`. -/
def isAnchored : CoreExpr → Bool
  | .start => true
  | .capture _ sub => isAnchored sub
  | .concat a _ => isAnchored a
  | .alt a b => isAnchored a && isAnchored b
  | .repeat_ sub min _ _ => decide (min > 0) && isAnchored sub
  | .empty | .fail | .class_ _ | .end_ => false

/-! ## 2. Unbounded Raw Bytecode & Region Invariants -/

/-- Index-free instruction representation used while constructing bytecode;
    converted to `Spec.Regex.Inst code.length` once all targets are proven in bounds. -/
inductive RawInst where
  | fail
  | accept
  | fork (first second : Nat)
  | beginPath (next : Nat)
  | endPath (next : Nat)
  | save (slot next : Nat)
  | byte (lo hi : UInt8) (next : Nat)
  deriving DecidableEq, Repr

/-- Every target PC of `inst` is either `exit` or strictly inside `[lo, hi)`. -/
def RawInst.TargetsIn (lo hi exit : Nat) : RawInst → Prop
  | .fail | .accept => True
  | .fork a b => (a = exit ∨ (lo ≤ a ∧ a < hi)) ∧ (b = exit ∨ (lo ≤ b ∧ b < hi))
  | .beginPath d | .endPath d | .save _ d | .byte _ _ d => d = exit ∨ (lo ≤ d ∧ d < hi)

/-- Every target PC of `inst` is strictly less than `n`. -/
def RawInst.TargetsLt (n : Nat) : RawInst → Prop
  | .fail | .accept => True
  | .fork a b => a < n ∧ b < n
  | .beginPath d | .endPath d | .save _ d | .byte _ _ d => d < n

/-- Every `byte` instruction has an ordered ASCII interval `lo ≤ hi < 128`. -/
def RawInst.ValidByte : RawInst → Prop
  | .byte lo hi _ => lo.toNat ≤ hi.toNat ∧ hi.toNat < 128
  | _ => True

/-- Every `save` instruction writes a slot belonging to a group in `caps`. -/
def RawInst.SaveIn (caps : List Nat) : RawInst → Prop
  | .save s _ => (s / 2) ∈ caps
  | _ => True

private theorem in_mono {lo lo' hi hi' exit d : Nat}
    (h : d = exit ∨ (lo ≤ d ∧ d < hi)) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    d = exit ∨ (lo' ≤ d ∧ d < hi') := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨by omega, by omega⟩

private theorem in_redirect {lo hi mid exit d : Nat}
    (h : d = mid ∨ (lo ≤ d ∧ d < hi)) (hmid : mid = exit ∨ (lo ≤ mid ∧ mid < hi)) :
    d = exit ∨ (lo ≤ d ∧ d < hi) := by
  rcases h with rfl | h1
  · exact hmid
  · exact Or.inr h1

private theorem in_lt {lo hi exit n d : Nat}
    (h : d = exit ∨ (lo ≤ d ∧ d < hi)) (hexit : exit < n) (hhi : hi ≤ n) :
    d < n := by
  rcases h with rfl | ⟨_, h2⟩ <;> omega

theorem RawInst.TargetsIn.mono {lo lo' hi hi' exit : Nat} {inst : RawInst}
    (h : inst.TargetsIn lo hi exit) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    inst.TargetsIn lo' hi' exit := by
  cases inst with
  | fail | accept => trivial
  | fork _ _ => exact ⟨in_mono h.1 hlo hhi, in_mono h.2 hlo hhi⟩
  | beginPath _ | endPath _ | save _ _ | byte _ _ _ => exact in_mono h hlo hhi

theorem RawInst.TargetsIn.redirect {lo hi mid exit : Nat} {inst : RawInst}
    (h : inst.TargetsIn lo hi mid) (hmid : mid = exit ∨ (lo ≤ mid ∧ mid < hi)) :
    inst.TargetsIn lo hi exit := by
  cases inst with
  | fail | accept => trivial
  | fork _ _ => exact ⟨in_redirect h.1 hmid, in_redirect h.2 hmid⟩
  | beginPath _ | endPath _ | save _ _ | byte _ _ _ => exact in_redirect h hmid

theorem RawInst.TargetsIn.toLt {lo hi exit n : Nat} {inst : RawInst}
    (h : inst.TargetsIn lo hi exit) (hexit : exit < n) (hhi : hi ≤ n) :
    inst.TargetsLt n := by
  cases inst with
  | fail | accept => trivial
  | fork _ _ => exact ⟨in_lt h.1 hexit hhi, in_lt h.2 hexit hhi⟩
  | beginPath _ | endPath _ | save _ _ | byte _ _ _ => exact in_lt h hexit hhi

theorem RawInst.SaveIn.mono {xs ys : List Nat} {inst : RawInst}
    (h : inst.SaveIn xs) (hsub : ∀ g ∈ xs, g ∈ ys) : inst.SaveIn ys := by
  cases inst with
  | save _ _ => exact hsub _ h
  | _ => trivial

def RawInst.toInst (n : Nat) : (inst : RawInst) → inst.TargetsLt n → Regex.Inst n
  | .fail, _ => .fail
  | .accept, _ => .accept
  | .fork a b, h => .fork ⟨a, h.1⟩ ⟨b, h.2⟩
  | .beginPath d, h => .beginPath ⟨d, h⟩
  | .endPath d, h => .endPath ⟨d, h⟩
  | .save s d, h => .save s ⟨d, h⟩
  | .byte lo hi d, h => .byte lo hi ⟨d, h⟩

/-! ## 3. Pure Bytecode Compiler Matching `regex_ir::compile_program` -/

def bitSet (mask : Nat) (b : Nat) : Bool :=
  ((mask >>> b) &&& 1) != 0

def findRunEnd (mask : Nat) (hi : Nat) : Nat :=
  if hi < 127 then
    if bitSet mask (hi + 1) then findRunEnd mask (hi + 1) else hi
  else hi
termination_by 127 - hi

theorem findRunEnd_bounds (mask hi : Nat) (hhi : hi < 128) :
    hi ≤ findRunEnd mask hi ∧ findRunEnd mask hi ≤ 127 := by
  rw [findRunEnd.eq_def]
  by_cases hlt : hi < 127
  · simp only [hlt, ↓reduceIte]
    cases hbit : bitSet mask (hi + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have ih := findRunEnd_bounds mask (hi + 1) (by omega)
      omega
  · simp only [hlt, ↓reduceIte]; omega
termination_by 127 - hi

theorem findRunEnd_spec (mask hi : Nat) (hhi : hi < 128) (hset : bitSet mask hi = true) :
    (∀ k, hi ≤ k → k ≤ findRunEnd mask hi → bitSet mask k = true) ∧
    (findRunEnd mask hi < 127 → bitSet mask (findRunEnd mask hi + 1) = false) := by
  rw [findRunEnd.eq_def]
  by_cases hlt : hi < 127
  · simp only [hlt, ↓reduceIte]
    cases hbit : bitSet mask (hi + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun k hk1 hk2 => ?_, fun _ => hbit⟩
      have heq : k = hi := by omega
      exact heq ▸ hset
    · simp only [↓reduceIte]
      have ⟨ih1, ih2⟩ := findRunEnd_spec mask (hi + 1) (by omega) hbit
      refine ⟨fun k hk1 hk2 => ?_, ih2⟩
      by_cases heq : k = hi
      · exact heq ▸ hset
      · exact ih1 k (by omega) hk2
  · simp only [hlt, ↓reduceIte]
    refine ⟨fun k hk1 hk2 => ?_, fun h => False.elim h⟩
    have heq : k = hi := by omega
    exact heq ▸ hset
termination_by 127 - hi

def compileClassLoop (code : List RawInst) (mask next : Nat)
    (entry : Option Nat) (b : Nat) : List RawInst × Nat :=
  if hb : b < 128 then
    if bitSet mask b then
      let hi := findRunEnd mask b
      let leaf := code.length
      let code₁ := code ++ [.byte (UInt8.ofNat b) (UInt8.ofNat hi) next]
      let (code₂, entry') := match entry with
        | none => (code₁, some leaf)
        | some prev => (code₁ ++ [.fork prev leaf], some code₁.length)
      let nextB := if hi == 127 then 128 else hi + 1
      compileClassLoop code₂ mask next entry' nextB
    else
      compileClassLoop code mask next entry (b + 1)
  else
    match entry with
    | some id => (code, id)
    | none => (code ++ [.fail], code.length)
termination_by 128 - b
decreasing_by
  · have h := findRunEnd_bounds mask b hb
    split <;> omega
  · omega

def compileClass (code : List RawInst) (mask next : Nat) : List RawInst × Nat :=
  compileClassLoop code mask next none 0

def makeFork (greedy : Bool) (body skip : Nat) : RawInst :=
  if greedy then .fork body skip else .fork skip body

def compileOptional (step : List RawInst → Nat → List RawInst × Nat)
    (code : List RawInst) (cont : Nat) (count : Nat) (greedy : Bool) : List RawInst × Nat :=
  match count with
  | 0 => (code, cont)
  | k + 1 =>
    let (code₁, body) := step code cont
    let forkPc := code₁.length
    let code₂ := code₁ ++ [makeFork greedy body cont]
    compileOptional step code₂ forkPc k greedy

def compileMandatory (step : List RawInst → Nat → List RawInst × Nat)
    (code : List RawInst) (cont : Nat) (count : Nat) : List RawInst × Nat :=
  match count with
  | 0 => (code, cont)
  | k + 1 =>
    let (code₁, nextCont) := step code cont
    compileMandatory step code₁ nextCont k

def compileExpr (code : List RawInst) (e : CoreExpr) (next : Nat) : List RawInst × Nat :=
  match e with
  | .empty => (code, next)
  | .fail => (code ++ [.fail], code.length)
  | .class_ mask => compileClass code mask next
  | .start => (code ++ [.beginPath next], code.length)
  | .end_ => (code ++ [.endPath next], code.length)
  | .capture group sub =>
    let endPc := code.length
    let code₁ := code ++ [.save (2 * group + 1) next]
    let (code₂, bodyPc) := compileExpr code₁ sub endPc
    (code₂ ++ [.save (2 * group) bodyPc], code₂.length)
  | .concat a b =>
    let (code₁, bPc) := compileExpr code b next
    compileExpr code₁ a bPc
  | .alt a b =>
    let (code₁, aPc) := compileExpr code a next
    let (code₂, bPc) := compileExpr code₁ b next
    (code₂ ++ [.fork aPc bPc], code₂.length)
  | .repeat_ sub min max greedy =>
    match max with
    | some hi =>
      if hi < min then
        (code ++ [.fail], code.length)
      else
        let (code₁, optPc) := compileOptional (compileExpr · sub ·) code next (hi - min) greedy
        compileMandatory (compileExpr · sub ·) code₁ optPc min
    | none =>
      let plusPc := code.length
      let code₁ := code ++ [.fail]
      let (code₂, bodyPc) := compileExpr code₁ sub plusPc
      let code₃ := code₂.set plusPc (makeFork greedy bodyPc next)
      if min == 0 then
        (code₃ ++ [makeFork greedy bodyPc next], code₃.length)
      else
        compileMandatory (compileExpr · sub ·) code₃ bodyPc (min - 1)

/-- Compile `e` wrapped in group 0 (`Save 0 -> e -> Save 1 -> Accept`),
    matching `regex_ir::compile_program` instruction-for-instruction. -/
def compileRaw (e : CoreExpr) : List RawInst × Nat :=
  let code₀ : List RawInst := [.accept, .save 1 0]
  let (code₁, body) := compileExpr code₀ e 1
  (code₁ ++ [.save 0 body], code₁.length)

/-! ## 4. Region & Well-Formedness Proofs -/

/-- Structural region invariant for one `compileExpr` call:
    - Existing prefix `0..code.length` is strictly untouched.
    - Returned entry PC is either `next` or freshly allocated in `[code.length, code'.length)`.
    - Every freshly allocated instruction targets only `{next} ∪ [code.length, code'.length)`,
      has valid ASCII byte bounds, and only saves slots whose group is in `caps`. -/
structure Region (code code' : List RawInst) (entry next : Nat) (caps : List Nat) : Prop where
  len_le : code.length ≤ code'.length
  prefix_eq : ∀ i < code.length, code'[i]? = code[i]?
  entry_in : entry = next ∨ (code.length ≤ entry ∧ entry < code'.length)
  insts_ok : ∀ i (hi : i < code'.length), code.length ≤ i →
    (code'[i]'hi).TargetsIn code.length code'.length next ∧
    (code'[i]'hi).ValidByte ∧
    (code'[i]'hi).SaveIn caps

private theorem getElem_append_check {α : Type} {xs : List α} {x : α} {i : Nat}
    (hi : i < (xs ++ [x]).length) :
    (xs ++ [x])[i]'hi = if h : i < xs.length then xs[i]'h else x := by
  by_cases h : i < xs.length
  · simp [h, List.getElem_append_left]
  · have heq : i = xs.length := by simp at hi; omega
    subst heq
    simp

private theorem uint8_toNat_ofNat_lt {n : Nat} (hn : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt hn]

private theorem push_region {code : List RawInst} {inst : RawInst} {next : Nat} {caps : List Nat}
    (ht : inst.TargetsIn code.length (code.length + 1) next)
    (hb : inst.ValidByte) (hs : inst.SaveIn caps) :
    Region code (code ++ [inst]) code.length next caps where
  len_le := by simp
  prefix_eq i hi := List.getElem?_append_left hi
  entry_in := Or.inr ⟨Nat.le_refl _, by simp⟩
  insts_ok i hi hge := by
    have heq : i = code.length := by simp at hi; omega
    subst heq
    simpa using ⟨ht, hb, hs⟩

theorem region_append_inst {base code : List RawInst} {inst : RawInst}
    {entry next : Nat} {caps : List Nat}
    (r : Region base code entry next caps)
    (ht : inst.TargetsIn base.length (code.length + 1) next)
    (hb : inst.ValidByte) (hs : inst.SaveIn caps) :
    Region base (code ++ [inst]) code.length next caps where
  len_le := by have := r.len_le; simp; omega
  prefix_eq i hi := by
    rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi r.len_le)]
    exact r.prefix_eq i hi
  entry_in := Or.inr ⟨r.len_le, by simp⟩
  insts_ok i hi hge := by
    rw [getElem_append_check hi]
    split
    · rename_i hlt
      have ⟨t, b, s⟩ := r.insts_ok i hlt hge
      exact ⟨t.mono (Nat.le_refl _) (by simp), b, s⟩
    · simpa only [List.length_append, List.length_singleton] using ⟨ht, hb, hs⟩

/-- Compose two consecutive regions where the second starts at `mid` (whose
    entry lies in `{next} ∪ [base.length, code₁.length)`). -/
theorem region_chain {base code₁ code₂ : List RawInst}
    {e₁ e₂ mid next : Nat} {caps₁ caps₂ caps : List Nat}
    (r₁ : Region base code₁ e₁ next caps₁)
    (r₂ : Region code₁ code₂ e₂ mid caps₂)
    (hmid : mid = next ∨ (base.length ≤ mid ∧ mid < code₁.length))
    (hsub₁ : ∀ g ∈ caps₁, g ∈ caps) (hsub₂ : ∀ g ∈ caps₂, g ∈ caps) :
    Region base code₂ e₂ next caps where
  len_le := Nat.le_trans r₁.len_le r₂.len_le
  prefix_eq i hi := by
    rw [r₂.prefix_eq i (Nat.lt_of_lt_of_le hi r₁.len_le)]
    exact r₁.prefix_eq i hi
  entry_in := by
    rcases r₂.entry_in with rfl | ⟨h1, h2⟩
    · rcases hmid with rfl | ⟨m1, m2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m1, Nat.lt_of_lt_of_le m2 r₂.len_le⟩
    · exact Or.inr ⟨Nat.le_trans r₁.len_le h1, h2⟩
  insts_ok i hi hge := by
    by_cases hlt : i < code₁.length
    · have heq := r₂.prefix_eq i hlt
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at heq
      rw [Option.some.inj heq]
      have ⟨t, vb, vs⟩ := r₁.insts_ok i hlt hge
      exact ⟨t.mono (Nat.le_refl _) r₂.len_le, vb, vs.mono hsub₁⟩
    · have ⟨t, vb, vs⟩ := r₂.insts_ok i hi (by omega)
      have hmid' : mid = next ∨ (base.length ≤ mid ∧ mid < code₂.length) := by
        rcases hmid with rfl | ⟨m1, m2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m1, Nat.lt_of_lt_of_le m2 r₂.len_le⟩
      exact ⟨(t.mono r₁.len_le (Nat.le_refl _)).redirect hmid', vb, vs.mono hsub₂⟩

private theorem compileClassLoop_region (base code : List RawInst) (mask next : Nat)
    (entry : Option Nat) (b : Nat)
    (hlen : base.length ≤ code.length)
    (hpre : ∀ i < base.length, code[i]? = base[i]?)
    (hent : ∀ id, entry = some id → base.length ≤ id ∧ id < code.length)
    (hinst : ∀ i (hi : i < code.length), base.length ≤ i →
      (code[i]'hi).TargetsIn base.length code.length next ∧
      (code[i]'hi).ValidByte ∧ (code[i]'hi).SaveIn []) :
    let res := compileClassLoop code mask next entry b
    Region base res.1 res.2 next [] := by
  rw [compileClassLoop.eq_def]
  by_cases hb : b < 128
  · simp only [hb, ↓reduceDIte]
    cases hbit : bitSet mask b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact compileClassLoop_region base code mask next entry (b + 1) hlen hpre hent hinst
    · simp only [↓reduceIte]
      generalize hhi : findRunEnd mask b = hi
      have hbounds : b ≤ hi ∧ hi ≤ 127 := hhi ▸ findRunEnd_bounds mask b hb
      let code₁ := code ++ [.byte (UInt8.ofNat b) (UInt8.ofNat hi) next]
      have hlen₁ : base.length ≤ code₁.length := by simp [code₁]; omega
      have hpre₁ : ∀ i < base.length, code₁[i]? = base[i]? := fun i hlt => by
        rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hlt hlen)]
        exact hpre i hlt
      have hbyte_valid : (RawInst.byte (UInt8.ofNat b) (UInt8.ofNat hi) next).ValidByte := by
        simp only [RawInst.ValidByte, uint8_toNat_ofNat_lt (by omega : b < 256),
          uint8_toNat_ofNat_lt (by omega : hi < 256)]
        omega
      have hinst₁ : ∀ i (hi' : i < code₁.length), base.length ≤ i →
          (code₁[i]'hi').TargetsIn base.length code₁.length next ∧
          (code₁[i]'hi').ValidByte ∧ (code₁[i]'hi').SaveIn [] := by
        intro i hi' hge
        rw [getElem_append_check hi']
        split
        · rename_i hlt
          have ⟨t, vb, vs⟩ := hinst i hlt hge
          exact ⟨t.mono (Nat.le_refl _) (by simp [code₁]), vb, vs⟩
        · exact ⟨Or.inl rfl, hbyte_valid, trivial⟩
      cases hentry : entry with
      | none =>
        exact compileClassLoop_region base code₁ mask next (some code.length)
          (if hi == 127 then 128 else hi + 1)
          hlen₁ hpre₁
          (fun id hid => by cases hid; exact ⟨hlen, by simp [code₁]⟩)
          hinst₁
      | some prev =>
        have hprev := hent prev hentry
        let code₂ := code₁ ++ [.fork prev code.length]
        exact compileClassLoop_region base code₂ mask next (some code₁.length)
          (if hi == 127 then 128 else hi + 1)
          (by simp [code₂, code₁]; omega)
          (fun i hlt => by
            rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hlt hlen₁)]
            exact hpre₁ i hlt)
          (fun id hid => by cases hid; exact ⟨hlen₁, by simp [code₂]⟩)
          (fun i hi' hge => by
            rw [getElem_append_check hi']
            split
            · rename_i hlt
              have ⟨t, vb, vs⟩ := hinst₁ i hlt hge
              exact ⟨t.mono (Nat.le_refl _) (by simp [code₂]), vb, vs⟩
            · refine ⟨⟨Or.inr ⟨hprev.1, by simp [code₂, code₁]; omega⟩,
                Or.inr ⟨hlen, by simp [code₂, code₁]⟩⟩, trivial, trivial⟩)
  · simp only [hb, ↓reduceDIte]
    cases hentry : entry with
    | some id =>
      exact ⟨hlen, hpre, Or.inr (hent id hentry), hinst⟩
    | none =>
      refine ⟨by simp; omega,
        fun i hlt => by rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hlt hlen)]; exact hpre i hlt,
        Or.inr ⟨hlen, by simp⟩,
        fun i hi' hge => ?_⟩
      change ((code ++ [RawInst.fail])[i]'hi').TargetsIn base.length (code ++ [RawInst.fail]).length next ∧
        ((code ++ [RawInst.fail])[i]'hi').ValidByte ∧
        ((code ++ [RawInst.fail])[i]'hi').SaveIn []
      rw [getElem_append_check hi']
      split
      · rename_i hlt
        have ⟨t, vb, vs⟩ := hinst i hlt hge
        exact ⟨t.mono (Nat.le_refl _) (by simp), vb, vs⟩
      · exact ⟨trivial, trivial, trivial⟩
termination_by 128 - b
decreasing_by
  · omega
  · split <;> omega
  · split <;> omega

private theorem compileOptional_region
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat}
    (hstep : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (code : List RawInst) (cont count : Nat) (greedy : Bool) :
    let res := compileOptional step code cont count greedy
    Region code res.1 res.2 cont caps := by
  induction count generalizing code cont with
  | zero =>
    simp only [compileOptional]
    exact ⟨Nat.le_refl _, fun _ _ => rfl, Or.inl rfl, fun i hi hge => by omega⟩
  | succ k ih =>
    simp only [compileOptional]
    rcases h1 : step code cont with ⟨code₁, body⟩
    have r1 := hstep code cont
    rw [h1] at r1
    dsimp only at r1 ⊢
    have hfork_t : (makeFork greedy body cont).TargetsIn code.length (code₁.length + 1) cont := by
      have hb : body = cont ∨ (code.length ≤ body ∧ body < code₁.length + 1) := by
        rcases r1.entry_in with rfl | ⟨a, b⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, by omega⟩
      cases greedy <;> simp only [makeFork, RawInst.TargetsIn]
      · exact ⟨Or.inl rfl, hb⟩
      · exact ⟨hb, Or.inl rfl⟩
    have hfork_v : (makeFork greedy body cont).ValidByte := by cases greedy <;> trivial
    have hfork_s : (makeFork greedy body cont).SaveIn caps := by cases greedy <;> trivial
    have r2 := region_append_inst r1 hfork_t hfork_v hfork_s
    have r3 := ih (code₁ ++ [makeFork greedy body cont]) code₁.length
    exact region_chain r2 r3 (Or.inr ⟨r1.len_le, by simp⟩) (fun _ h => h) (fun _ h => h)

private theorem compileMandatory_region
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat}
    (hstep : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (code : List RawInst) (cont count : Nat) :
    let res := compileMandatory step code cont count
    Region code res.1 res.2 cont caps := by
  induction count generalizing code cont with
  | zero =>
    simp only [compileMandatory]
    exact ⟨Nat.le_refl _, fun _ _ => rfl, Or.inl rfl, fun i hi hge => by omega⟩
  | succ k ih =>
    simp only [compileMandatory]
    rcases h1 : step code cont with ⟨code₁, c₁⟩
    have r1 := hstep code cont
    rw [h1] at r1
    dsimp only at r1 ⊢
    exact region_chain r1 (ih code₁ c₁) r1.entry_in (fun _ h => h) (fun _ h => h)

theorem compileExpr_region (code : List RawInst) (e : CoreExpr) (next : Nat) :
    let res := compileExpr code e next
    Region code res.1 res.2 next e.captures := by
  induction e generalizing code next with
  | empty =>
    simp only [compileExpr]
    exact ⟨Nat.le_refl _, fun _ _ => rfl, Or.inl rfl, fun i hi hge => by omega⟩
  | fail =>
    simp only [compileExpr]
    exact push_region trivial trivial trivial
  | class_ mask =>
    simp only [compileExpr, compileClass]
    exact compileClassLoop_region code code mask next none 0 (Nat.le_refl _)
      (fun _ _ => rfl) (fun _ h => by cases h) (fun i hi hge => by omega)
  | start =>
    simp only [compileExpr]
    exact push_region (Or.inl rfl) trivial trivial
  | end_ =>
    simp only [compileExpr]
    exact push_region (Or.inl rfl) trivial trivial
  | capture group sub ih =>
    simp only [compileExpr, CoreExpr.captures]
    have r0 : Region code (code ++ [.save (2 * group + 1) next]) code.length next (group :: sub.captures) :=
      push_region (Or.inl rfl) trivial (by simp [RawInst.SaveIn, show (2 * group + 1) / 2 = group by omega])
    have r1 := ih (code ++ [.save (2 * group + 1) next]) code.length
    cases h1 : compileExpr (code ++ [.save (2 * group + 1) next]) sub code.length with
    | mk code₂ bodyPc =>
      rw [h1] at r1
      dsimp only at r1 ⊢
      have r12 : Region code code₂ bodyPc next (group :: sub.captures) :=
        region_chain r0 r1 (Or.inr ⟨Nat.le_refl _, by simp⟩) (fun _ h => h)
          (fun g hg => List.mem_cons_of_mem _ hg)
      have hbody : bodyPc = next ∨ (code.length ≤ bodyPc ∧ bodyPc < code₂.length + 1) := by
        rcases r12.entry_in with rfl | ⟨a, b⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, by omega⟩
      have hopen_s : (RawInst.save (2 * group) bodyPc).SaveIn (group :: sub.captures) := by
        simp [RawInst.SaveIn, show (2 * group) / 2 = group by omega]
      exact region_append_inst r12 hbody trivial hopen_s
  | concat a b iha ihb =>
    simp only [compileExpr, CoreExpr.captures]
    rcases hb : compileExpr code b next with ⟨code₁, bPc⟩
    have rb := ihb code next
    rw [hb] at rb
    dsimp only at rb ⊢
    exact region_chain rb (iha code₁ bPc) rb.entry_in
      (fun g hg => List.mem_append_right _ hg) (fun g hg => List.mem_append_left _ hg)
  | alt a b iha ihb =>
    simp only [compileExpr, CoreExpr.captures]
    rcases ha : compileExpr code a next with ⟨code₁, aPc⟩
    have ra := iha code next
    rw [ha] at ra
    dsimp only at ra ⊢
    rcases hb : compileExpr code₁ b next with ⟨code₂, bPc⟩
    have rb := ihb code₁ next
    rw [hb] at rb
    dsimp only at rb ⊢
    have r12 : Region code code₂ bPc next (a.captures ++ b.captures) :=
      region_chain ra rb (Or.inl rfl)
        (fun g hg => List.mem_append_left _ hg) (fun g hg => List.mem_append_right _ hg)
    have ha_in : aPc = next ∨ (code.length ≤ aPc ∧ aPc < code₂.length + 1) := by
      rcases ra.entry_in with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, by have := rb.len_le; omega⟩
    have hb_in : bPc = next ∨ (code.length ≤ bPc ∧ bPc < code₂.length + 1) := by
      rcases r12.entry_in with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, by omega⟩
    exact region_append_inst r12 ⟨ha_in, hb_in⟩ trivial trivial
  | repeat_ sub min max greedy ih =>
    simp only [compileExpr, CoreExpr.captures]
    cases max with
    | some hi =>
      by_cases hbad : hi < min
      · simp only [hbad, ↓reduceIte]
        exact push_region trivial trivial trivial
      · simp only [hbad, ↓reduceIte]
        rcases hopt : compileOptional (compileExpr · sub ·) code next (hi - min) greedy with ⟨code₁, optPc⟩
        have ropt := compileOptional_region ih code next (hi - min) greedy
        rw [hopt] at ropt
        dsimp only at ropt ⊢
        exact region_chain ropt (compileMandatory_region ih code₁ optPc min)
          ropt.entry_in (fun _ h => h) (fun _ h => h)
    | none =>
      have rsub := ih (code ++ [.fail]) code.length
      cases hsub : compileExpr (code ++ [.fail]) sub code.length with
      | mk code₂ bodyPc =>
        rw [hsub] at rsub
        dsimp only at rsub ⊢
        have hlen₂ : code.length + 1 ≤ code₂.length := by simpa using rsub.len_le
        have hbody_in : code.length ≤ bodyPc ∧ bodyPc < code₂.length := by
          rcases rsub.entry_in with rfl | ⟨h1, h2⟩
          · exact ⟨Nat.le_refl _, by omega⟩
          · simp at h1; exact ⟨by omega, h2⟩
        generalize hcode₃ : code₂.set code.length (makeFork greedy bodyPc next) = code₃
        have hlen₃ : code₃.length = code₂.length := hcode₃ ▸ List.length_set
        have hfork_t : (makeFork greedy bodyPc next).TargetsIn code.length code₃.length next := by
          have hb : bodyPc = next ∨ (code.length ≤ bodyPc ∧ bodyPc < code₃.length) :=
            Or.inr ⟨hbody_in.1, by omega⟩
          cases greedy <;> simp only [makeFork, RawInst.TargetsIn]
          · exact ⟨Or.inl rfl, hb⟩
          · exact ⟨hb, Or.inl rfl⟩
        have hfork_v : (makeFork greedy bodyPc next).ValidByte := by cases greedy <;> trivial
        have hfork_s : (makeFork greedy bodyPc next).SaveIn sub.captures := by cases greedy <;> trivial
        have r3 : Region code code₃ bodyPc next sub.captures := by
          refine ⟨by omega, ?_, Or.inr ⟨hbody_in.1, by omega⟩, ?_⟩
          · intro i hi
            rw [← hcode₃, List.getElem?_set_ne (by omega), rsub.prefix_eq i (by simp; omega)]
            exact List.getElem?_append_left hi
          · intro i hi hge
            by_cases heq : i = code.length
            · subst heq
              have hget : code₃[code.length]'hi = makeFork greedy bodyPc next := by
                subst hcode₃; simp
              rw [hget]
              exact ⟨hfork_t, hfork_v, hfork_s⟩
            · have hlt₂ : i < code₂.length := by omega
              have hget : code₃[i]'hi = code₂[i]'hlt₂ := by
                subst hcode₃
                exact List.getElem_set_ne (by omega : code.length ≠ i) hi
              rw [hget]
              have ⟨t, vb, vs⟩ := rsub.insts_ok i hlt₂ (by simp; omega)
              have t' : (code₂[i]'hlt₂).TargetsIn code.length code₃.length next :=
                (t.mono (by simp : code.length ≤ (code ++ [RawInst.fail]).length)
                  (by omega : code₂.length ≤ code₃.length)).redirect
                  (Or.inr ⟨Nat.le_refl _, by omega⟩)
              exact ⟨t', vb, vs⟩
        cases hmin : (min == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact region_chain r3 (compileMandatory_region ih code₃ bodyPc (min - 1))
            r3.entry_in (fun _ h => h) (fun _ h => h)
        · simp only [↓reduceIte]
          exact region_append_inst r3
            (hfork_t.mono (Nat.le_refl _) (Nat.le_succ code₃.length)) hfork_v hfork_s

private theorem compileRaw_wf_aux {code₁ : List RawInst} {body : Nat} {caps : List Nat}
    (r : Region [.accept, .save 1 0] code₁ body 1 caps) :
    let raw := (code₁ ++ [.save 0 body], code₁.length)
    2 < raw.1.length ∧
    raw.2 < raw.1.length ∧
    raw.1[0]? = some .accept ∧
    raw.1[1]? = some (.save 1 0) ∧
    (∀ i (hi : i < raw.1.length),
      (raw.1[i]'hi).TargetsLt raw.1.length ∧ (raw.1[i]'hi).ValidByte) := by
  dsimp only
  have hlen₁ : 2 ≤ code₁.length := r.len_le
  have hlen_app : (code₁ ++ [RawInst.save 0 body]).length = code₁.length + 1 := by simp
  have hbody : body < code₁.length := by
    rcases r.entry_in with rfl | ⟨_, h2⟩ <;> omega
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (by omega), r.prefix_eq 0 (by simp)]; rfl
  · rw [List.getElem?_append_left (by omega), r.prefix_eq 1 (by simp)]; rfl
  · intro i hi
    rw [getElem_append_check hi]
    split
    · rename_i hlt
      by_cases h0 : i = 0
      · subst h0
        have h := r.prefix_eq 0 (by simp)
        rw [List.getElem?_eq_getElem hlt] at h
        rw [Option.some.inj h]; exact ⟨trivial, trivial⟩
      · by_cases h1' : i = 1
        · subst h1'
          have h := r.prefix_eq 1 (by simp)
          rw [List.getElem?_eq_getElem hlt] at h
          rw [Option.some.inj h]; exact ⟨by simp [RawInst.TargetsLt], trivial⟩
        · have ⟨t, vb, _⟩ := r.insts_ok i hlt (by simp; omega)
          exact ⟨t.toLt (by omega) (by omega), vb⟩
    · exact ⟨by simp [RawInst.TargetsLt]; omega, trivial⟩

/-- Complete well-formedness of `compileRaw e`: all target PCs are strictly in
    bounds, all byte ranges are ordered ASCII intervals, and the wrapper
    instructions `0 = accept`, `1 = save 1 0`, `entry = save 0 body` are intact. -/
theorem compileRaw_wf (e : CoreExpr) :
    let raw := compileRaw e
    2 < raw.1.length ∧
    raw.2 < raw.1.length ∧
    raw.1[0]? = some .accept ∧
    raw.1[1]? = some (.save 1 0) ∧
    (∀ i (hi : i < raw.1.length),
      (raw.1[i]'hi).TargetsLt raw.1.length ∧ (raw.1[i]'hi).ValidByte) :=
  compileRaw_wf_aux (compileExpr_region [.accept, .save 1 0] e 1)

/-- Total compilation from `CoreExpr` to the Tier-0 `Spec.Regex.Program`. -/
def compileProgram (e : CoreExpr) : Regex.Program :=
  let raw := compileRaw e
  let wf := compileRaw_wf e
  { size := raw.1.length
    entry := ⟨raw.2, wf.2.1⟩
    code := fun q => (raw.1[q.val]'q.isLt).toInst raw.1.length (wf.2.2.2.2 q.val q.isLt).1 }

theorem compileProgram_size (e : CoreExpr) :
    (compileProgram e).size = (compileRaw e).1.length := rfl

theorem compileProgram_entry (e : CoreExpr) :
    (compileProgram e).entry.val = (compileRaw e).2 := rfl

/-! ## 5. Concrete `ReadPattern` Assembly -/

/-- Pure frontend regex lowering: parses an ASCII pattern string into the
    unified `CoreExpr` IR together with its capture-group name table. -/
abbrev Frontend := String → Option (CoreExpr × List (Option String))

/-- Concrete `Contract.ReadPattern` combining any `Frontend` with the verified
    `compileProgram` bytecode compiler and `Contract.Template.requestedGroups`. -/
def read (frontend : Frontend) : Contract.ReadPattern := fun regex repl =>
  match frontend regex with
  | none => none
  | some (expr, names) => some ⟨compileProgram expr, Template.requestedGroups names repl⟩

theorem read_groups_nodup (frontend : Frontend) (regex : String) (repl : Option String)
    {p : Contract.Pattern} (h : read frontend regex repl = some p) :
    p.groups.Nodup := by
  unfold read at h
  cases hf : frontend regex with
  | none => simp [hf] at h
  | some pair =>
    rcases pair with ⟨expr, names⟩
    simp only [hf, Option.some.injEq] at h
    subst h
    cases repl with
    | none => exact List.nodup_nil
    | some s => exact Template.groups_nodup _ _

theorem read_groups_lt (frontend : Frontend) (regex : String) (repl : Option String)
    {expr : CoreExpr} {names : List (Option String)} {p : Contract.Pattern}
    (hf : frontend regex = some (expr, names))
    (h : read frontend regex repl = some p) :
    ∀ g ∈ p.groups, g < names.length := by
  unfold read at h
  simp only [hf, Option.some.injEq] at h
  subst h
  cases repl with
  | none => simp [Template.requestedGroups]
  | some s =>
    intro g hg
    simp only [Template.requestedGroups, Template.parseString] at hg
    have hlt := Template.groups_lt _ _ g hg
    simpa using hlt

theorem read_program_eq (frontend : Frontend) (regex : String) (repl : Option String)
    {expr : CoreExpr} {names : List (Option String)} {p : Contract.Pattern}
    (hf : frontend regex = some (expr, names))
    (h : read frontend regex repl = some p) :
    p.program = compileProgram expr := by
  unfold read at h
  simp only [hf, Option.some.injEq] at h
  subst h
  rfl

theorem read_none_repl (frontend : Frontend) (regex : String)
    {expr : CoreExpr} {names : List (Option String)}
    (hf : frontend regex = some (expr, names)) :
    read frontend regex none = some ⟨compileProgram expr, []⟩ := by
  simp [read, hf, Template.requestedGroups]

end GateStudy.Contract.Pattern
