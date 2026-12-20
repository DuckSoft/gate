import Frontend.PatternPairing
import Frontend.HostProof
import TDFA.Repeat

/-!
# Universal Recognition Equivalence for `Contract.Pattern.compileProgram` (Step 6b-ii)

Proves `compile_recognizes`: for **every** `CoreExpr` `e` and every canonical
ASCII path `p : Path128`, the 7-instruction capture program `compileProgram e`
(lowered by `regex_ir::compile_program`) matches `p` if and only if the
recognition expression `eraseBody e` (emitted by `automaton::Nfa::emit`)
matches `p`.

Together with `HostProof.MainCall.direct` (`compile_main`), this universally
discharges the recognition-vs-capture agreement obligation for every regex
pattern without any per-pattern `NumberedProof.Layout` or `AlgebraProof.Equivalent`
witness.
-/

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.Contract.Pattern
open GateStudy.TDFA GateStudy.TDFA.Fragment GateStudy.TDFA.Language
open GateStudy.EdgeProof GateStudy.TrieProof GateStudy.TableProof
open GateStudy.NumberedProof GateStudy.PatternPairing

namespace GateStudy.PatternRecognize

/-! ## 1. Recognition Erasure & Byte-Mask Agreement -/

/-- Truncate a `Nat` bitmask to `U128` (`0..128` bits preserved verbatim). -/
def u128OfNat (m : Nat) : U128 :=
  UScalar.ofNatCore (m % 2 ^ 128) (Nat.mod_lt _ (by decide))

/-- Recognition expression emitted by `automaton::Nfa::emit` for a `CoreExpr`. -/
def eraseBody : CoreExpr → NumberedProof.Body
  | .empty => .atom .Always
  | .fail => .atom (.Bytes 0#u128)
  | .class_ mask => .atom (.Bytes (u128OfNat mask))
  | .start => .atom .Start
  | .end_ => .atom .End
  | .capture _ sub => eraseBody sub
  | .concat a b => .concat (eraseBody a) (eraseBody b)
  | .alt a b => .orElse (eraseBody a) (eraseBody b)
  | .repeat_ sub min max _ =>
    match max with
    | some hi =>
      if hi < min then .atom (.Bytes 0#u128)
      else Repeat.lower .Always (eraseBody sub) min (some hi)
    | none => Repeat.lower .Always (eraseBody sub) min none

abbrev evalBody (p : Path128) (e : CoreExpr) : Rel Path128 :=
  Thompson.meaning (Wiring.interpret (label p) (eraseBody e))

private theorem and_two_pow_ne_zero_iff (a k : Nat) :
    (a &&& 2 ^ k) ≠ 0 ↔ a.testBit k = true := by
  constructor
  · intro hne
    cases htb : a.testBit k with
    | true => rfl
    | false =>
      exfalso
      apply hne
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases heq : k = j
      · subst heq; simp [htb]
      · simp [heq]
  · intro htb heq
    have h := congrArg (fun n => n.testBit k) heq
    simp [Nat.testBit_and, htb] at h

private theorem bitSet_iff_testBit (mask b : Nat) :
    bitSet mask b = true ↔ mask.testBit b = true := by
  unfold bitSet
  simp only [bne_iff_ne]
  have h1 : (1 : Nat) = 2 ^ 0 := rfl
  rw [h1, and_two_pow_ne_zero_iff, Nat.testBit_shiftRight, Nat.add_zero]

theorem accepts_u128OfNat (m : Nat) (b : Fin 128) :
    ClosureProof.accepts (mask b) (.Bytes (u128OfNat m)) = true ↔ bitSet m b.val = true := by
  unfold ClosureProof.accepts mask u128OfNat
  simp only [UScalar.ofNatCore_val_eq, bne_iff_ne]
  rw [and_two_pow_ne_zero_iff, Nat.testBit_mod_two_pow, decide_eq_true b.isLt, Bool.true_and]
  exact (bitSet_iff_testBit m b.val).symm

private theorem char_le_iff (a : Nat) (b : Fin 128) (ha : a < 128) :
    UInt8.ofNat a ≤ char b ↔ a ≤ b.val := by
  simp [UInt8.le_iff_toNat_le, char,
    Nat.mod_eq_of_lt (by omega : a < 256), Nat.mod_eq_of_lt (by omega : b.val < 256)]

private theorem le_char_iff (b : Fin 128) (a : Nat) (ha : a < 128) :
    char b ≤ UInt8.ofNat a ↔ b.val ≤ a := by
  simp [UInt8.le_iff_toNat_le, char,
    Nat.mod_eq_of_lt (by omega : a < 256), Nat.mod_eq_of_lt (by omega : b.val < 256)]

/-! ## 2. Step-Indexed Raw Bytecode Reachability & Inversion Lemmas -/

/-- Step-indexed walk in `code` from PC `q` at path prefix `x` to PC `exit` at
    path prefix `y`, matching `EdgeProof.label p` step-for-step. -/
inductive Reach (code : List RawInst) (p : Path128) (exit : Nat) :
    Nat → Path128 → Path128 → Nat → Prop where
  | done {x} : Reach code p exit exit x x 0
  | fork {q a b d x y n} (hq : q ≠ exit) (op : code[q]? = some (.fork a b))
      (side : d = a ∨ d = b) (next : Reach code p exit d x y n) :
      Reach code p exit q x y (n + 1)
  | save {q s d x y n} (hq : q ≠ exit) (op : code[q]? = some (.save s d))
      (next : Reach code p exit d x y n) :
      Reach code p exit q x y (n + 1)
  | start {q d y n} (hq : q ≠ exit) (op : code[q]? = some (.beginPath d))
      (next : Reach code p exit d [] y n) :
      Reach code p exit q [] y (n + 1)
  | stop {q d y n} (hq : q ≠ exit) (op : code[q]? = some (.endPath d))
      (next : Reach code p exit d p y n) :
      Reach code p exit q p y (n + 1)
  | byte {q lo hi d x y n} {b : Fin 128} (hq : q ≠ exit)
      (op : code[q]? = some (.byte lo hi d))
      (hne : x ≠ p) (htest : lo ≤ char b ∧ char b ≤ hi)
      (next : Reach code p exit d (x ++ [b]) y n) :
      Reach code p exit q x y (n + 1)

private theorem reach_done_iff {code : List RawInst} {p : Path128} {exit : Nat} {x y : Path128} :
    (∃ n, Reach code p exit exit x y n) ↔ x = y := by
  constructor
  · rintro ⟨n, h⟩
    cases h with
    | done => rfl
    | fork hq | save hq | start hq | stop hq | byte hq => exact False.elim (hq rfl)
  · rintro rfl; exact ⟨0, .done⟩

private theorem reach_fail_inv {code : List RawInst} {p : Path128} {exit q n : Nat}
    {x y : Path128} (hq : q ≠ exit) (op : code[q]? = some .fail)
    (hr : Reach code p exit q x y n) : False := by
  generalize heq : q = q' at hr hq op
  cases hr with
  | done => exact hq rfl
  | fork _ op' | save _ op' | start _ op' | stop _ op' | byte _ op' => rw [op] at op'; cases op'

private theorem reach_fork_inv {code : List RawInst} {p : Path128} {exit q a b n : Nat}
    {x y : Path128} (hq : q ≠ exit) (op : code[q]? = some (.fork a b))
    (hr : Reach code p exit q x y n) :
    ∃ m < n, Reach code p exit a x y m ∨ Reach code p exit b x y m := by
  generalize heq : q = q' at hr hq op
  cases hr with
  | done => exact False.elim (hq rfl)
  | fork _ op' side hr' =>
    rw [op] at op'; cases op'
    rcases side with rfl | rfl
    · exact ⟨_, Nat.lt_succ_self _, Or.inl hr'⟩
    · exact ⟨_, Nat.lt_succ_self _, Or.inr hr'⟩
  | save _ op' | start _ op' | stop _ op' | byte _ op' => rw [op] at op'; cases op'

private theorem reach_save_inv {code : List RawInst} {p : Path128} {exit q s d n : Nat}
    {x y : Path128} (hq : q ≠ exit) (op : code[q]? = some (.save s d))
    (hr : Reach code p exit q x y n) :
    ∃ m < n, Reach code p exit d x y m := by
  generalize heq : q = q' at hr hq op
  cases hr with
  | done => exact False.elim (hq rfl)
  | save _ op' hr' => rw [op] at op'; cases op'; exact ⟨_, Nat.lt_succ_self _, hr'⟩
  | fork _ op' | start _ op' | stop _ op' | byte _ op' => rw [op] at op'; cases op'

private theorem reach_start_inv {code : List RawInst} {p : Path128} {exit q d n : Nat}
    {x y : Path128} (hq : q ≠ exit) (op : code[q]? = some (.beginPath d))
    (hr : Reach code p exit q x y n) :
    x = [] ∧ ∃ m < n, Reach code p exit d [] y m := by
  generalize heq : q = q' at hr hq op
  cases hr with
  | done => exact False.elim (hq rfl)
  | start _ op' hr' => rw [op] at op'; cases op'; exact ⟨rfl, _, Nat.lt_succ_self _, hr'⟩
  | fork _ op' | save _ op' | stop _ op' | byte _ op' => rw [op] at op'; cases op'

private theorem reach_stop_inv {code : List RawInst} {p : Path128} {exit q d n : Nat}
    {x y : Path128} (hq : q ≠ exit) (op : code[q]? = some (.endPath d))
    (hr : Reach code p exit q x y n) :
    x = p ∧ ∃ m < n, Reach code p exit d p y m := by
  generalize heq : q = q' at hr hq op
  cases hr with
  | done => exact False.elim (hq rfl)
  | stop _ op' hr' => rw [op] at op'; cases op'; exact ⟨rfl, _, Nat.lt_succ_self _, hr'⟩
  | fork _ op' | save _ op' | start _ op' | byte _ op' => rw [op] at op'; cases op'

private theorem reach_byte_inv {code : List RawInst} {p : Path128} {exit q d n : Nat}
    {lo hi : UInt8} {x y : Path128} (hq : q ≠ exit) (op : code[q]? = some (.byte lo hi d))
    (hr : Reach code p exit q x y n) :
    ∃ b : Fin 128, x ≠ p ∧ lo ≤ char b ∧ char b ≤ hi ∧
      ∃ m < n, Reach code p exit d (x ++ [b]) y m := by
  generalize heq : q = q' at hr hq op
  cases hr with
  | done => exact False.elim (hq rfl)
  | byte _ op' hne htest hr' =>
    rw [op] at op'; cases op'
    exact ⟨_, hne, htest.1, htest.2, _, Nat.lt_succ_self _, hr'⟩
  | fork _ op' | save _ op' | start _ op' | stop _ op' => rw [op] at op'; cases op'

private theorem reach_region_congr {code code' : List RawInst} {p : Path128}
    {lo hi exit q : Nat} {x y : Path128} {n : Nat}
    (hq : q = exit ∨ (lo ≤ q ∧ q < hi))
    (hclosed : ∀ i inst, lo ≤ i → i < hi → code[i]? = some inst → inst.TargetsIn lo hi exit)
    (hagree : ∀ i, lo ≤ i → i < hi → code'[i]? = code[i]?)
    (hr : Reach code p exit q x y n) :
    Reach code' p exit q x y n := by
  induction hr with
  | done => exact .done
  | @fork q' a b d x y m hne op side _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · have ht := hclosed q' _ h1 h2 op
      have hd : d = exit ∨ (lo ≤ d ∧ d < hi) := by rcases side with rfl | rfl; exact ht.1; exact ht.2
      exact .fork hne ((hagree q' h1 h2).trans op) side (ih hd)
  | @save q' s d x y m hne op _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · exact .save hne ((hagree q' h1 h2).trans op) (ih (hclosed q' _ h1 h2 op))
  | @start q' d y m hne op _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · exact .start hne ((hagree q' h1 h2).trans op) (ih (hclosed q' _ h1 h2 op))
  | @stop q' d y m hne op _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · exact .stop hne ((hagree q' h1 h2).trans op) (ih (hclosed q' _ h1 h2 op))
  | @byte q' lo' hi' d x y m b hne op hneP htest _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · exact .byte hne ((hagree q' h1 h2).trans op) hneP htest (ih (hclosed q' _ h1 h2 op))

private theorem reach_compose_region {code : List RawInst} {p : Path128}
    {lo hi mid exit q : Nat} {x y z : Path128} {n₁ n₂ : Nat}
    (hq : q = mid ∨ (lo ≤ q ∧ q < hi))
    (hout : ¬ (lo ≤ exit ∧ exit < hi))
    (hclosed : ∀ i inst, lo ≤ i → i < hi → code[i]? = some inst → inst.TargetsIn lo hi mid)
    (h₁ : Reach code p mid q x y n₁) (h₂ : Reach code p exit mid y z n₂) :
    Reach code p exit q x z (n₁ + n₂) := by
  induction h₁ with
  | done => simpa using h₂
  | @fork q' a b d x y m hne op side _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · have ht := hclosed q' _ h1 h2 op
      have hd : d = mid ∨ (lo ≤ d ∧ d < hi) := by rcases side with rfl | rfl; exact ht.1; exact ht.2
      have hqe : q' ≠ exit := fun e => hout (e ▸ ⟨h1, h2⟩)
      simpa [Nat.succ_add] using Reach.fork hqe op side (ih hd h₂)
  | @save q' s d x y m hne op _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · have hqe : q' ≠ exit := fun e => hout (e ▸ ⟨h1, h2⟩)
      simpa [Nat.succ_add] using Reach.save hqe op (ih (hclosed q' _ h1 h2 op) h₂)
  | @start q' d y m hne op _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · have hqe : q' ≠ exit := fun e => hout (e ▸ ⟨h1, h2⟩)
      simpa [Nat.succ_add] using Reach.start hqe op (ih (hclosed q' _ h1 h2 op) h₂)
  | @stop q' d y m hne op _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · have hqe : q' ≠ exit := fun e => hout (e ▸ ⟨h1, h2⟩)
      simpa [Nat.succ_add] using Reach.stop hqe op (ih (hclosed q' _ h1 h2 op) h₂)
  | @byte q' lo' hi' d x y m b hne op hneP htest _ ih =>
    rcases hq with rfl | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · have hqe : q' ≠ exit := fun e => hout (e ▸ ⟨h1, h2⟩)
      simpa [Nat.succ_add] using Reach.byte hqe op hneP htest (ih (hclosed q' _ h1 h2 op) h₂)

private theorem reach_split_region {code : List RawInst} {p : Path128}
    {lo hi mid exit q : Nat} {x z : Path128} {n : Nat}
    (hq : q = mid ∨ (lo ≤ q ∧ q < hi))
    (hout : ¬ (lo ≤ exit ∧ exit < hi))
    (hclosed : ∀ i inst, lo ≤ i → i < hi → code[i]? = some inst → inst.TargetsIn lo hi mid)
    (hr : Reach code p exit q x z n) :
    ∃ y n₁ n₂, n₁ + n₂ = n ∧ Reach code p mid q x y n₁ ∧ Reach code p exit mid y z n₂ := by
  induction hr with
  | done =>
    rcases hq with rfl | hbad
    · exact ⟨_, 0, 0, rfl, .done, .done⟩
    · exact False.elim (hout hbad)
  | @fork q' a b d x z m hne op side next ih =>
    by_cases hqm : q' = mid
    · subst hqm
      exact ⟨x, 0, m + 1, by omega, .done, .fork hne op side next⟩
    · rcases hq with hbad | ⟨h1, h2⟩
      · exact False.elim (hqm hbad)
      · have ht := hclosed q' _ h1 h2 op
        have hd : d = mid ∨ (lo ≤ d ∧ d < hi) := by rcases side with rfl | rfl; exact ht.1; exact ht.2
        obtain ⟨y, n₁, n₂, hsum, r₁, r₂⟩ := ih hd
        exact ⟨y, n₁ + 1, n₂, by omega, .fork hqm op side r₁, r₂⟩
  | @save q' s d x z m hne op next ih =>
    by_cases hqm : q' = mid
    · subst hqm
      exact ⟨x, 0, m + 1, by omega, .done, .save hne op next⟩
    · rcases hq with hbad | ⟨h1, h2⟩
      · exact False.elim (hqm hbad)
      · obtain ⟨y, n₁, n₂, hsum, r₁, r₂⟩ := ih (hclosed q' _ h1 h2 op)
        exact ⟨y, n₁ + 1, n₂, by omega, .save hqm op r₁, r₂⟩
  | @start q' d z m hne op next ih =>
    by_cases hqm : q' = mid
    · subst hqm
      exact ⟨[], 0, m + 1, by omega, .done, .start hne op next⟩
    · rcases hq with hbad | ⟨h1, h2⟩
      · exact False.elim (hqm hbad)
      · obtain ⟨y, n₁, n₂, hsum, r₁, r₂⟩ := ih (hclosed q' _ h1 h2 op)
        exact ⟨y, n₁ + 1, n₂, by omega, .start hqm op r₁, r₂⟩
  | @stop q' d z m hne op next ih =>
    by_cases hqm : q' = mid
    · subst hqm
      exact ⟨p, 0, m + 1, by omega, .done, .stop hne op next⟩
    · rcases hq with hbad | ⟨h1, h2⟩
      · exact False.elim (hqm hbad)
      · obtain ⟨y, n₁, n₂, hsum, r₁, r₂⟩ := ih (hclosed q' _ h1 h2 op)
        exact ⟨y, n₁ + 1, n₂, by omega, .stop hqm op r₁, r₂⟩
  | @byte q' lo' hi' d x z m b hne op hneP htest next ih =>
    by_cases hqm : q' = mid
    · subst hqm
      exact ⟨x, 0, m + 1, by omega, .done, .byte hne op hneP htest next⟩
    · rcases hq with hbad | ⟨h1, h2⟩
      · exact False.elim (hqm hbad)
      · obtain ⟨y, n₁, n₂, hsum, r₁, r₂⟩ := ih (hclosed q' _ h1 h2 op)
        exact ⟨y, n₁ + 1, n₂, by omega, .byte hqm op hneP htest r₁, r₂⟩

private theorem region_closed {base code : List RawInst} {e next : Nat} {caps : List Nat}
    (r : Region base code e next caps) :
    ∀ i inst, base.length ≤ i → i < code.length → code[i]? = some inst →
      inst.TargetsIn base.length code.length next := by
  intro i inst h1 h2 hget
  have heq : code[i]'h2 = inst := Option.some.inj (by rwa [List.getElem?_eq_getElem h2] at hget)
  exact heq ▸ (r.insts_ok i h2 h1).1

private theorem reach_append_iff {base code code' : List RawInst} {p : Path128}
    {e next : Nat} {caps : List Nat} {x y : Path128}
    (r : Region base code e next caps)
    (hpre : ∀ i < code.length, code'[i]? = code[i]?) :
    (∃ n, Reach code' p next e x y n) ↔ (∃ n, Reach code p next e x y n) := by
  have hcl := region_closed r
  have hcl' : ∀ i inst, base.length ≤ i → i < code.length → code'[i]? = some inst →
      inst.TargetsIn base.length code.length next := by
    intro i inst h1 h2 hget
    rw [hpre i h2] at hget
    exact hcl i inst h1 h2 hget
  constructor
  · rintro ⟨n, hr⟩
    exact ⟨n, reach_region_congr r.entry_in hcl' (fun i _ h2 => (hpre i h2).symm) hr⟩
  · rintro ⟨n, hr⟩
    exact ⟨n, reach_region_congr r.entry_in hcl (fun i _ h2 => hpre i h2) hr⟩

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
          rcases r1.entry_in with rfl | ⟨a, b⟩; exact Or.inl rfl; exact Or.inr ⟨a, by omega⟩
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

/-! ## 3. Structural Equivalence `compileExpr_reach` -/

private theorem compileClassLoop_reach (base code : List RawInst) (p : Path128)
    (mask next : Nat) (entry : Option Nat) (b : Nat)
    (hnext : next < base.length)
    (hlen : base.length ≤ code.length)
    (hent : ∀ id, entry = some id → base.length ≤ id ∧ id < code.length)
    (hinst : ∀ i inst, base.length ≤ i → i < code.length → code[i]? = some inst →
      inst.TargetsIn base.length code.length next)
    (hcur : ∀ x y, (match entry with | none => False | some id => ∃ n, Reach code p next id x y n) ↔
      ∃ c : Fin 128, c.val < b ∧ x ≠ p ∧ y = x ++ [c] ∧ bitSet mask c.val = true) :
    ∀ x y, (∃ n, Reach (compileClassLoop code mask next entry b).1 p next
      (compileClassLoop code mask next entry b).2 x y n) ↔
      ∃ c : Fin 128, x ≠ p ∧ y = x ++ [c] ∧ bitSet mask c.val = true := by
  rw [compileClassLoop.eq_def]
  by_cases hb : b < 128
  · simp only [hb, ↓reduceDIte]
    cases hbit : bitSet mask b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply compileClassLoop_reach base code p mask next entry (b + 1) hnext hlen hent hinst
      intro x y
      rw [hcur x y]
      constructor
      · rintro ⟨c, hlt, hne, hy, hset⟩; exact ⟨c, by omega, hne, hy, hset⟩
      · rintro ⟨c, hlt, hne, hy, hset⟩
        have hne_b : c.val ≠ b := fun eq => by rw [eq, hbit] at hset; simp at hset
        exact ⟨c, by omega, hne, hy, hset⟩
    · simp only [↓reduceIte]
      generalize hhi : findRunEnd mask b = hi
      have hbounds : b ≤ hi ∧ hi ≤ 127 := hhi ▸ findRunEnd_bounds mask b hb
      have ⟨hrun, _⟩ := hhi ▸ findRunEnd_spec mask b hb hbit
      let leaf := code.length
      let code₁ := code ++ [RawInst.byte (UInt8.ofNat b) (UInt8.ofNat hi) next]
      have hlen₁ : base.length ≤ code₁.length := by simp [code₁]; omega
      have hinst₁ : ∀ i inst, base.length ≤ i → i < code₁.length → code₁[i]? = some inst →
          inst.TargetsIn base.length code₁.length next := by
        intro i inst h1 h2 hget
        by_cases hlt : i < code.length
        · rw [List.getElem?_append_left hlt] at hget
          exact (hinst i inst h1 hlt hget).mono (Nat.le_refl _) (by simp [code₁])
        · have heq : i = code.length := by simp [code₁] at h2; omega
          subst heq; simp [code₁] at hget; subst hget; exact Or.inl rfl
      have hleaf_reach : ∀ (codeX : List RawInst),
          codeX[leaf]? = some (.byte (UInt8.ofNat b) (UInt8.ofNat hi) next) →
          ∀ x y, (∃ n, Reach codeX p next leaf x y n) ↔
            ∃ c : Fin 128, b ≤ c.val ∧ c.val ≤ hi ∧ x ≠ p ∧ y = x ++ [c] := by
        intro codeX hop x y
        have hne_leaf : leaf ≠ next := by omega
        constructor
        · rintro ⟨n, hr⟩
          obtain ⟨c, hneP, ht1, ht2, m, _, hr'⟩ := reach_byte_inv hne_leaf hop hr
          have hy : x ++ [c] = y := reach_done_iff.mp ⟨m, hr'⟩
          exact ⟨c, (char_le_iff b c hb).mp ht1, (le_char_iff c hi (by omega)).mp ht2, hneP, hy.symm⟩
        · rintro ⟨c, hc1, hc2, hneP, rfl⟩
          exact ⟨1, .byte hne_leaf hop hneP
            ⟨(char_le_iff b c hb).mpr hc1, (le_char_iff c hi (by omega)).mpr hc2⟩ .done⟩
      have hnextB_iff : ∀ c : Fin 128,
          (c.val < b ∨ (b ≤ c.val ∧ c.val ≤ hi)) ∧ bitSet mask c.val = true ↔
          c.val < (if hi == 127 then 128 else hi + 1) ∧ bitSet mask c.val = true := by
        intro c
        constructor
        · rintro ⟨h1 | ⟨_, h2⟩, hset⟩
          · refine ⟨?_, hset⟩; split <;> omega
          · refine ⟨?_, hset⟩; split <;> omega
        · rintro ⟨hlt, hset⟩
          refine ⟨?_, hset⟩
          split at hlt
          · rename_i h127
            have : hi = 127 := by simpa using h127
            have := c.isLt; omega
          · omega
      cases hentry : entry with
      | none =>
        rw [hentry] at hcur
        apply compileClassLoop_reach base code₁ p mask next (some leaf)
          (if hi == 127 then 128 else hi + 1) hnext hlen₁
          (fun id hid => by cases hid; exact ⟨hlen, by simp [code₁, leaf]⟩)
          hinst₁
        intro x y
        dsimp only
        rw [hleaf_reach code₁ (by simp [code₁, leaf])]
        constructor
        · rintro ⟨c, hc1, hc2, hneP, hy⟩
          have hset := hrun c.val hc1 hc2
          exact ⟨c, ((hnextB_iff c).mp ⟨Or.inr ⟨hc1, hc2⟩, hset⟩).1, hneP, hy, hset⟩
        · rintro ⟨c, hlt, hneP, hy, hset⟩
          rcases ((hnextB_iff c).mpr ⟨hlt, hset⟩).1 with hltb | ⟨hc1, hc2⟩
          · exact False.elim ((hcur x y).mpr ⟨c, hltb, hneP, hy, hset⟩)
          · exact ⟨c, hc1, hc2, hneP, hy⟩
      | some prev =>
        rw [hentry] at hcur
        have hprev := hent prev hentry
        let code₂ := code₁ ++ [RawInst.fork prev leaf]
        have hinst₂ : ∀ i inst, base.length ≤ i → i < code₂.length → code₂[i]? = some inst →
            inst.TargetsIn base.length code₂.length next := by
          intro i inst h1 h2 hget
          by_cases hlt : i < code₁.length
          · rw [List.getElem?_append_left hlt] at hget
            exact (hinst₁ i inst h1 hlt hget).mono (Nat.le_refl _) (by simp [code₂])
          · have heq : i = code₁.length := by simp [code₂] at h2; omega
            subst heq; simp [code₂] at hget; subst hget
            exact ⟨Or.inr ⟨hprev.1, by simp [code₂, code₁]; omega⟩,
              Or.inr ⟨hlen, by simp [code₂, code₁, leaf]⟩⟩
        apply compileClassLoop_reach base code₂ p mask next (some code₁.length)
          (if hi == 127 then 128 else hi + 1) hnext (by simp [code₂, code₁]; omega)
          (fun id hid => by cases hid; exact ⟨hlen₁, by simp [code₂]⟩)
          hinst₂
        intro x y
        dsimp only
        have hfork_op : code₂[code₁.length]? = some (.fork prev leaf) := by simp [code₂]
        have hne_fork : code₁.length ≠ next := by omega
        have hprev_iff : (∃ n, Reach code₂ p next prev x y n) ↔
            (∃ n, Reach code p next prev x y n) := by
          have hagree : ∀ i, base.length ≤ i → i < code.length → code₂[i]? = code[i]? := by
            intro i _ hlt
            rw [List.getElem?_append_left (by simp [code₁]; omega),
              List.getElem?_append_left hlt]
          have hinst_c2 : ∀ i inst, base.length ≤ i → i < code.length → code₂[i]? = some inst →
              inst.TargetsIn base.length code.length next := by
            intro i inst h1 h2 hget
            rw [hagree i h1 h2] at hget
            exact hinst i inst h1 h2 hget
          constructor
          · rintro ⟨n, hr⟩
            exact ⟨n, reach_region_congr (Or.inr hprev) hinst_c2 (fun i h1 h2 => (hagree i h1 h2).symm) hr⟩
          · rintro ⟨n, hr⟩
            exact ⟨n, reach_region_congr (Or.inr hprev) hinst hagree hr⟩
        have hleaf_op2 : code₂[leaf]? = some (.byte (UInt8.ofNat b) (UInt8.ofNat hi) next) := by
          rw [List.getElem?_append_left (by simp [code₁, leaf])]
          simp [code₁, leaf]
        constructor
        · rintro ⟨n, hr⟩
          obtain ⟨m, _, hr' | hr'⟩ := reach_fork_inv hne_fork hfork_op hr
          · obtain ⟨c, hltb, hneP, hy, hset⟩ := (hcur x y).mp (hprev_iff.mp ⟨m, hr'⟩)
            exact ⟨c, ((hnextB_iff c).mp ⟨Or.inl hltb, hset⟩).1, hneP, hy, hset⟩
          · obtain ⟨c, hc1, hc2, hneP, hy⟩ := (hleaf_reach code₂ hleaf_op2 x y).mp ⟨m, hr'⟩
            have hset := hrun c.val hc1 hc2
            exact ⟨c, ((hnextB_iff c).mp ⟨Or.inr ⟨hc1, hc2⟩, hset⟩).1, hneP, hy, hset⟩
        · rintro ⟨c, hlt, hneP, hy, hset⟩
          rcases ((hnextB_iff c).mpr ⟨hlt, hset⟩).1 with hltb | ⟨hc1, hc2⟩
          · obtain ⟨n, hr⟩ := hprev_iff.mpr ((hcur x y).mpr ⟨c, hltb, hneP, hy, hset⟩)
            exact ⟨n + 1, .fork hne_fork hfork_op (Or.inl rfl) hr⟩
          · obtain ⟨n, hr⟩ := (hleaf_reach code₂ hleaf_op2 x y).mpr ⟨c, hc1, hc2, hneP, hy⟩
            exact ⟨n + 1, .fork hne_fork hfork_op (Or.inr rfl) hr⟩
  · simp only [hb, ↓reduceDIte]
    cases hentry : entry with
    | some id =>
      rw [hentry] at hcur
      dsimp only at hcur
      intro x y
      dsimp only
      rw [hcur x y]
      constructor
      · rintro ⟨c, _, hne, hy, hset⟩; exact ⟨c, hne, hy, hset⟩
      · rintro ⟨c, hne, hy, hset⟩; exact ⟨c, by have := c.isLt; omega, hne, hy, hset⟩
    | none =>
      rw [hentry] at hcur
      intro x y
      dsimp only
      constructor
      · rintro ⟨n, hr⟩
        exact False.elim (reach_fail_inv (by omega) (by simp) hr)
      · rintro ⟨c, hne, hy, hset⟩
        exact False.elim ((hcur x y).mpr ⟨c, by have := c.isLt; omega, hne, hy, hset⟩)
termination_by 128 - b
decreasing_by
  · omega
  · split <;> omega
  · split <;> omega

private theorem compileOptional_reach
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat}
    {p : Path128} {rel : Rel Path128}
    (hreg : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (hstep : ∀ code next, next < code.length →
      ∀ x y, (∃ n, Reach (step code next).1 p next (step code next).2 x y n) ↔ rel x y)
    (code : List RawInst) (cont count : Nat) (greedy : Bool) (hcont : cont < code.length) :
    ∀ x y, (∃ n, Reach (compileOptional step code cont count greedy).1 p cont
      (compileOptional step code cont count greedy).2 x y n) ↔
      ∃ k ≤ count, Repeat.steps rel k x y := by
  induction count generalizing code cont with
  | zero =>
    intro x y
    simp only [compileOptional]
    rw [reach_done_iff]
    constructor
    · rintro rfl; exact ⟨0, Nat.le_refl _, rfl⟩
    · rintro ⟨k, hk, hst⟩
      have : k = 0 := by omega
      subst this; exact hst
  | succ k ih =>
    simp only [compileOptional]
    cases h1 : step code cont with
    | mk code₁ body =>
      have r1 := hreg code cont; rw [h1] at r1; dsimp only at r1
      have hs1 := hstep code cont hcont; rw [h1] at hs1; dsimp only at hs1
      let code₂ := code₁ ++ [makeFork greedy body cont]
      have hft : (makeFork greedy body cont).TargetsIn code.length (code₁.length + 1) cont := by
        have hb : body = cont ∨ (code.length ≤ body ∧ body < code₁.length + 1) := by
          rcases r1.entry_in with rfl | ⟨a, b⟩; exact Or.inl rfl; exact Or.inr ⟨a, by omega⟩
        cases greedy <;> simp only [makeFork, RawInst.TargetsIn]
        · exact ⟨Or.inl rfl, hb⟩
        · exact ⟨hb, Or.inl rfl⟩
      have r2 := region_append_inst r1 hft (by cases greedy <;> trivial) (by cases greedy <;> trivial)
      have r3 := compileOptional_region_aux hreg code₂ code₁.length k greedy
      have ih' := ih code₂ code₁.length (by simp [code₂])
      have hfork_reach : ∀ u y, (∃ n, Reach code₂ p cont code₁.length u y n) ↔ u = y ∨ rel u y := by
        intro u y
        have hne : code₁.length ≠ cont := by have := r1.len_le; omega
        have hop : code₂[code₁.length]? = some (makeFork greedy body cont) := by simp [code₂]
        have hbody_iff : (∃ n, Reach code₂ p cont body u y n) ↔ rel u y := by
          rw [reach_append_iff r1 (fun i hi => List.getElem?_append_left hi), hs1]
        constructor
        · rintro ⟨n, hr⟩
          cases greedy
          · simp only [makeFork] at hop
            obtain ⟨m, _, hr' | hr'⟩ := reach_fork_inv hne hop hr
            · exact Or.inl (reach_done_iff.mp ⟨m, hr'⟩)
            · exact Or.inr (hbody_iff.mp ⟨m, hr'⟩)
          · simp only [makeFork] at hop
            obtain ⟨m, _, hr' | hr'⟩ := reach_fork_inv hne hop hr
            · exact Or.inr (hbody_iff.mp ⟨m, hr'⟩)
            · exact Or.inl (reach_done_iff.mp ⟨m, hr'⟩)
        · rintro (rfl | hrel)
          · cases greedy
            · exact ⟨1, .fork hne hop (Or.inl rfl) .done⟩
            · exact ⟨1, .fork hne hop (Or.inr rfl) .done⟩
          · obtain ⟨n, hr⟩ := hbody_iff.mpr hrel
            cases greedy
            · exact ⟨n + 1, .fork hne hop (Or.inr rfl) hr⟩
            · exact ⟨n + 1, .fork hne hop (Or.inl rfl) hr⟩
      have hfork_final : ∀ u y,
          (∃ n, Reach (compileOptional step code₂ code₁.length k greedy).1 p cont code₁.length u y n) ↔
          u = y ∨ rel u y := fun u y => by
        rw [reach_append_iff r2 r3.prefix_eq, hfork_reach]
      intro x y
      have hout : ¬ (code₂.length ≤ cont ∧ cont < (compileOptional step code₂ code₁.length k greedy).1.length) := by
        have := r1.len_le; simp [code₂]; omega
      constructor
      · rintro ⟨n, hr⟩
        obtain ⟨u, n₁, n₂, _, r₁', r₂'⟩ := reach_split_region r3.entry_in hout (region_closed r3) hr
        obtain ⟨j, hj, hst⟩ := (ih' x u).mp ⟨n₁, r₁'⟩
        rcases (hfork_final u y).mp ⟨n₂, r₂'⟩ with rfl | hrel
        · exact ⟨j, by omega, hst⟩
        · exact ⟨j + 1, by omega, Repeat.snoc hst hrel⟩
      · rintro ⟨j, hj, hst⟩
        by_cases hjle : j ≤ k
        · obtain ⟨n₁, r₁'⟩ := (ih' x y).mpr ⟨j, hjle, hst⟩
          obtain ⟨n₂, r₂'⟩ := (hfork_final y y).mpr (Or.inl rfl)
          exact ⟨n₁ + n₂, reach_compose_region r3.entry_in hout (region_closed r3) r₁' r₂'⟩
        · have heq : j = k + 1 := by omega
          subst heq
          obtain ⟨u, hst', hrel⟩ := (Repeat.add rel k 1 x y).mp hst
          have hrel' : rel u y := by obtain ⟨v, hv, rfl⟩ := hrel; exact hv
          obtain ⟨n₁, r₁'⟩ := (ih' x u).mpr ⟨k, Nat.le_refl _, hst'⟩
          obtain ⟨n₂, r₂'⟩ := (hfork_final u y).mpr (Or.inr hrel')
          exact ⟨n₁ + n₂, reach_compose_region r3.entry_in hout (region_closed r3) r₁' r₂'⟩

private theorem compileMandatory_reach
    {step : List RawInst → Nat → List RawInst × Nat} {caps : List Nat}
    {p : Path128} {rel : Rel Path128}
    (hreg : ∀ code next, Region code (step code next).1 (step code next).2 next caps)
    (hstep : ∀ code next, next < code.length →
      ∀ x y, (∃ n, Reach (step code next).1 p next (step code next).2 x y n) ↔ rel x y)
    (code : List RawInst) (cont count : Nat) (hcont : cont < code.length) :
    ∀ x y, (∃ n, Reach (compileMandatory step code cont count).1 p cont
      (compileMandatory step code cont count).2 x y n) ↔ Repeat.steps rel count x y := by
  induction count generalizing code cont with
  | zero =>
    intro x y
    simp only [compileMandatory, Repeat.steps]
    exact reach_done_iff
  | succ k ih =>
    simp only [compileMandatory]
    cases h1 : step code cont with
    | mk code₁ c₁ =>
      have r1 := hreg code cont; rw [h1] at r1; dsimp only at r1
      have hs1 := hstep code cont hcont; rw [h1] at hs1; dsimp only at hs1
      have hc₁ : c₁ < code₁.length := by
        rcases r1.entry_in with rfl | ⟨_, h2⟩
        · exact Nat.lt_of_lt_of_le hcont r1.len_le
        · exact h2
      have r2 := compileMandatory_region_aux hreg code₁ c₁ k
      have ih' := ih code₁ c₁ hc₁
      have hout : ¬ (code₁.length ≤ cont ∧ cont < (compileMandatory step code₁ c₁ k).1.length) := by
        have := r1.len_le; omega
      have hs1' : ∀ u y, (∃ n, Reach (compileMandatory step code₁ c₁ k).1 p cont c₁ u y n) ↔ rel u y :=
        fun u y => by rw [reach_append_iff r1 r2.prefix_eq, hs1]
      intro x y
      constructor
      · rintro ⟨n, hr⟩
        obtain ⟨u, n₁, n₂, _, r₁', r₂'⟩ := reach_split_region r2.entry_in hout (region_closed r2) hr
        exact Repeat.snoc ((ih' x u).mp ⟨n₁, r₁'⟩) ((hs1' u y).mp ⟨n₂, r₂'⟩)
      · intro hst
        obtain ⟨u, hst', h1step⟩ := (Repeat.add rel k 1 x y).mp hst
        have hrel : rel u y := by obtain ⟨v, hv, rfl⟩ := h1step; exact hv
        obtain ⟨n₁, r₁'⟩ := (ih' x u).mpr hst'
        obtain ⟨n₂, r₂'⟩ := (hs1' u y).mpr hrel
        exact ⟨n₁ + n₂, reach_compose_region r2.entry_in hout (region_closed r2) r₁' r₂'⟩

theorem compileExpr_reach (code : List RawInst) (e : CoreExpr) (next : Nat)
    (hnext : next < code.length) (p : Path128) (x y : Path128) :
    (∃ n, Reach (compileExpr code e next).1 p next (compileExpr code e next).2 x y n) ↔
      evalBody p e x y := by
  induction e generalizing code next x y with
  | empty =>
    simp only [compileExpr, evalBody, eraseBody, Wiring.interpret, Thompson.meaning, always]
    exact reach_done_iff
  | fail =>
    simp only [compileExpr, evalBody, eraseBody, Wiring.interpret, Thompson.meaning]
    constructor
    · rintro ⟨n, hr⟩
      exact False.elim (reach_fail_inv (by omega) (by simp) hr)
    · intro h
      rcases h with ⟨_, _, _, heps⟩ | ⟨_, _, _, hacc⟩
      · simp [ClosureProof.enabled] at heps
      · simp [ClosureProof.accepts] at hacc
  | class_ mask =>
    simp only [compileExpr, compileClass, evalBody, eraseBody, Wiring.interpret, Thompson.meaning]
    rw [compileClassLoop_reach code code p mask next none 0 hnext (Nat.le_refl _)
      (fun _ h => by cases h) (fun _ _ h1 h2 => by omega) (fun _ _ => by simp)]
    simp only [label, ClosureProof.enabled, accepts_u128OfNat]
    constructor
    · rintro ⟨c, hne, hy, hset⟩; exact Or.inr ⟨c, hne, hy, hset⟩
    · rintro (⟨_, _, _, hfalse⟩ | ⟨c, hne, hy, hset⟩)
      · simp at hfalse
      · exact ⟨c, hne, hy, hset⟩
  | start =>
    simp only [compileExpr, evalBody, eraseBody, Wiring.interpret, Thompson.meaning]
    have hne : code.length ≠ next := by omega
    have hop : (code ++ [RawInst.beginPath next])[code.length]? = some (.beginPath next) := by simp
    constructor
    · rintro ⟨n, hr⟩
      obtain ⟨rfl, m, _, hr'⟩ := reach_start_inv hne hop hr
      have hy := reach_done_iff.mp ⟨m, hr'⟩
      exact Or.inl ⟨hy.symm, false, by simp, by simp [ClosureProof.enabled]⟩
    · rintro (⟨rfl, _, _, heps⟩ | ⟨_, _, _, hacc⟩)
      · simp [ClosureProof.enabled] at heps
        subst heps
        exact ⟨1, .start hne hop .done⟩
      · simp [ClosureProof.accepts] at hacc
  | end_ =>
    simp only [compileExpr, evalBody, eraseBody, Wiring.interpret, Thompson.meaning]
    have hne : code.length ≠ next := by omega
    have hop : (code ++ [RawInst.endPath next])[code.length]? = some (.endPath next) := by simp
    constructor
    · rintro ⟨n, hr⟩
      obtain ⟨rfl, m, _, hr'⟩ := reach_stop_inv hne hop hr
      have hy := reach_done_iff.mp ⟨m, hr'⟩
      exact Or.inl ⟨hy.symm, true, fun _ => rfl, by simp [ClosureProof.enabled]⟩
    · rintro (⟨rfl, stop, hstop, heps⟩ | ⟨_, _, _, hacc⟩)
      · simp [ClosureProof.enabled] at heps
        have hx := hstop heps
        subst hx
        exact ⟨1, .stop hne hop .done⟩
      · simp [ClosureProof.accepts] at hacc
  | capture group sub ih =>
    simp only [compileExpr, evalBody, eraseBody]
    cases h1 : compileExpr (code ++ [RawInst.save (2 * group + 1) next]) sub code.length with
    | mk code₂ bodyPc =>
      have r1 := compileExpr_region (code ++ [RawInst.save (2 * group + 1) next]) sub code.length
      rw [h1] at r1; dsimp only at r1
      have hlen₂ : code.length + 1 ≤ code₂.length := by simpa using r1.len_le
      have hop_open : (code₂ ++ [RawInst.save (2 * group) bodyPc])[code₂.length]? =
          some (.save (2 * group) bodyPc) := by simp
      have hop_close : (code₂ ++ [RawInst.save (2 * group) bodyPc])[code.length]? =
          some (.save (2 * group + 1) next) := by
        rw [List.getElem?_append_left (by omega), r1.prefix_eq code.length (by simp)]; simp
      have hne_open : code₂.length ≠ next := by omega
      have hne_close : code.length ≠ next := by omega
      have hout : ¬ ((code ++ [RawInst.save (2 * group + 1) next]).length ≤ next ∧ next < code₂.length) := by
        simp; omega
      have hsub_iff : ∀ u v,
          (∃ n, Reach (code₂ ++ [RawInst.save (2 * group) bodyPc]) p code.length bodyPc u v n) ↔
          evalBody p sub u v := fun u v => by
        rw [reach_append_iff r1 (fun i hi => List.getElem?_append_left hi)]
        have := ih (code ++ [RawInst.save (2 * group + 1) next]) code.length (by simp) u v
        rw [h1] at this; exact this
      have hclose_iff : ∀ u v,
          (∃ n, Reach (code₂ ++ [RawInst.save (2 * group) bodyPc]) p next code.length u v n) ↔ u = v := by
        intro u v
        constructor
        · rintro ⟨n, hr⟩
          obtain ⟨m, _, hr'⟩ := reach_save_inv hne_close hop_close hr
          exact reach_done_iff.mp ⟨m, hr'⟩
        · rintro rfl; exact ⟨1, .save hne_close hop_close .done⟩
      have hcl_sub : ∀ i inst, (code ++ [RawInst.save (2 * group + 1) next]).length ≤ i →
          i < code₂.length → (code₂ ++ [RawInst.save (2 * group) bodyPc])[i]? = some inst →
          inst.TargetsIn (code ++ [RawInst.save (2 * group + 1) next]).length code₂.length code.length := by
        intro i inst h1' h2' hget
        rw [List.getElem?_append_left h2'] at hget
        exact region_closed r1 i inst h1' h2' hget
      constructor
      · rintro ⟨n, hr⟩
        obtain ⟨m, _, hr'⟩ := reach_save_inv hne_open hop_open hr
        obtain ⟨u, n₁, n₂, _, r₁', r₂'⟩ := reach_split_region r1.entry_in hout hcl_sub hr'
        have heq := (hclose_iff u y).mp ⟨n₂, r₂'⟩
        subst heq
        exact (hsub_iff x u).mp ⟨n₁, r₁'⟩
      · intro hsub
        obtain ⟨n₁, r₁'⟩ := (hsub_iff x y).mpr hsub
        obtain ⟨n₂, r₂'⟩ := (hclose_iff y y).mpr rfl
        exact ⟨n₁ + n₂ + 1, .save hne_open hop_open (reach_compose_region r1.entry_in hout hcl_sub r₁' r₂')⟩
  | concat a b iha ihb =>
    simp only [compileExpr, evalBody, eraseBody, Wiring.interpret, Thompson.meaning, Fragment.seq]
    cases hb : compileExpr code b next with
    | mk code₁ bPc =>
      have rb := compileExpr_region code b next; rw [hb] at rb; dsimp only at rb
      have ra := compileExpr_region code₁ a bPc
      have hb_lt : bPc < code₁.length := by
        rcases rb.entry_in with rfl | ⟨_, h2⟩
        · exact Nat.lt_of_lt_of_le hnext rb.len_le
        · exact h2
      have hout : ¬ (code₁.length ≤ next ∧ next < (compileExpr code₁ a bPc).1.length) := by
        have := rb.len_le; omega
      have hb_iff : ∀ u v, (∃ n, Reach (compileExpr code₁ a bPc).1 p next bPc u v n) ↔ evalBody p b u v :=
        fun u v => by
          rw [reach_append_iff rb ra.prefix_eq]
          have := ihb code next hnext u v; rw [hb] at this; exact this
      constructor
      · rintro ⟨n, hr⟩
        obtain ⟨u, n₁, n₂, _, r₁', r₂'⟩ := reach_split_region ra.entry_in hout (region_closed ra) hr
        exact ⟨u, (iha code₁ bPc hb_lt x u).mp ⟨n₁, r₁'⟩, (hb_iff u y).mp ⟨n₂, r₂'⟩⟩
      · rintro ⟨u, ha', hb'⟩
        obtain ⟨n₁, r₁'⟩ := (iha code₁ bPc hb_lt x u).mpr ha'
        obtain ⟨n₂, r₂'⟩ := (hb_iff u y).mpr hb'
        exact ⟨n₁ + n₂, reach_compose_region ra.entry_in hout (region_closed ra) r₁' r₂'⟩
  | alt a b iha ihb =>
    simp only [compileExpr, evalBody, eraseBody, Wiring.interpret, Thompson.meaning, Fragment.alt]
    cases ha : compileExpr code a next with
    | mk code₁ aPc =>
      cases hb : compileExpr code₁ b next with
      | mk code₂ bPc =>
        have ra := compileExpr_region code a next; rw [ha] at ra; dsimp only at ra
        have rb := compileExpr_region code₁ b next; rw [hb] at rb; dsimp only at rb
        have hnext1 : next < code₁.length := Nat.lt_of_lt_of_le hnext ra.len_le
        have hne : code₂.length ≠ next := by have := Nat.le_trans ra.len_le rb.len_le; omega
        have hop : (code₂ ++ [RawInst.fork aPc bPc])[code₂.length]? = some (.fork aPc bPc) := by simp
        have ha_iff : (∃ n, Reach (code₂ ++ [RawInst.fork aPc bPc]) p next aPc x y n) ↔ evalBody p a x y := by
          rw [reach_append_iff ra (fun i hi => by
            rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi rb.len_le)]; exact rb.prefix_eq i hi)]
          have := iha code next hnext x y; rw [ha] at this; exact this
        have hb_iff : (∃ n, Reach (code₂ ++ [RawInst.fork aPc bPc]) p next bPc x y n) ↔ evalBody p b x y := by
          rw [reach_append_iff rb (fun i hi => List.getElem?_append_left hi)]
          have := ihb code₁ next hnext1 x y; rw [hb] at this; exact this
        constructor
        · rintro ⟨n, hr⟩
          obtain ⟨m, _, hr' | hr'⟩ := reach_fork_inv hne hop hr
          · exact Or.inl (ha_iff.mp ⟨m, hr'⟩)
          · exact Or.inr (hb_iff.mp ⟨m, hr'⟩)
        · rintro (ha' | hb')
          · obtain ⟨n, hr⟩ := ha_iff.mpr ha'
            exact ⟨n + 1, .fork hne hop (Or.inl rfl) hr⟩
          · obtain ⟨n, hr⟩ := hb_iff.mpr hb'
            exact ⟨n + 1, .fork hne hop (Or.inr rfl) hr⟩
  | repeat_ sub min max greedy ih =>
    simp only [compileExpr, evalBody, eraseBody]
    have hreg : ∀ c n, Region c (compileExpr c sub n).1 (compileExpr c sub n).2 n sub.captures :=
      fun c n => compileExpr_region c sub n
    cases max with
    | some hi =>
      by_cases hbad : hi < min
      · simp only [hbad, ↓reduceIte, Wiring.interpret, Thompson.meaning]
        constructor
        · rintro ⟨n, hr⟩
          exact False.elim (reach_fail_inv (by omega) (by simp) hr)
        · intro h
          rcases h with ⟨_, _, _, heps⟩ | ⟨_, _, _, hacc⟩
          · simp [ClosureProof.enabled] at heps
          · simp [ClosureProof.accepts] at hacc
      · simp only [hbad, ↓reduceIte]
        rw [Repeat.correct (always p) (eraseBody sub) min (some hi) (fun _ h => by cases h; omega)]
        cases hopt : compileOptional (compileExpr · sub ·) code next (hi - min) greedy with
        | mk code₁ optPc =>
          have ropt := compileOptional_region_aux hreg code next (hi - min) greedy
          rw [hopt] at ropt; dsimp only at ropt
          have hopt_lt : optPc < code₁.length := by
            rcases ropt.entry_in with rfl | ⟨_, h2⟩
            · exact Nat.lt_of_lt_of_le hnext ropt.len_le
            · exact h2
          have rmand := compileMandatory_region_aux hreg code₁ optPc min
          have hout : ¬ (code₁.length ≤ next ∧ next < (compileMandatory (compileExpr · sub ·) code₁ optPc min).1.length) := by
            have := ropt.len_le; omega
          have hopt_iff : ∀ u v,
              (∃ n, Reach (compileMandatory (compileExpr · sub ·) code₁ optPc min).1 p next optPc u v n) ↔
              ∃ k ≤ hi - min, Repeat.steps (evalBody p sub) k u v := fun u v => by
            rw [reach_append_iff ropt rmand.prefix_eq]
            have h := compileOptional_reach hreg (fun c n hn => ih c n hn) code next (hi - min) greedy hnext u v
            rw [hopt] at h; exact h
          have hmand_iff : ∀ u v,
              (∃ n, Reach (compileMandatory (compileExpr · sub ·) code₁ optPc min).1 p optPc
                (compileMandatory (compileExpr · sub ·) code₁ optPc min).2 u v n) ↔
              Repeat.steps (evalBody p sub) min u v := fun u v =>
            compileMandatory_reach hreg (fun c n hn => ih c n hn) code₁ optPc min hopt_lt u v
          constructor
          · rintro ⟨n, hr⟩
            obtain ⟨u, n₁, n₂, _, r₁', r₂'⟩ := reach_split_region rmand.entry_in hout (region_closed rmand) hr
            have hst1 := (hmand_iff x u).mp ⟨n₁, r₁'⟩
            obtain ⟨k, hk, hst2⟩ := (hopt_iff u y).mp ⟨n₂, r₂'⟩
            exact ⟨min + k, by omega, (fun _ h => by cases h; omega),
              (Repeat.add _ _ _ _ _).mpr ⟨u, hst1, hst2⟩⟩
          · rintro ⟨k, hle, hhi_k, hst⟩
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
            obtain ⟨u, hst1, hst2⟩ := (Repeat.add _ _ _ _ _).mp hst
            obtain ⟨n₁, r₁'⟩ := (hmand_iff x u).mpr hst1
            obtain ⟨n₂, r₂'⟩ := (hopt_iff u y).mpr ⟨m, by have := hhi_k hi rfl; omega, hst2⟩
            exact ⟨n₁ + n₂, reach_compose_region rmand.entry_in hout (region_closed rmand) r₁' r₂'⟩
    | none =>
      rw [Repeat.correct (always p) (eraseBody sub) min none (fun _ h => by cases h)]
      cases hsub : compileExpr (code ++ [RawInst.fail]) sub code.length with
      | mk code₂ bodyPc =>
        have rsub := compileExpr_region (code ++ [RawInst.fail]) sub code.length
        rw [hsub] at rsub; dsimp only at rsub
        have hlen₂ : code.length + 1 ≤ code₂.length := by simpa using rsub.len_le
        let code₃ := code₂.set code.length (makeFork greedy bodyPc next)
        have hlen₃ : code₃.length = code₂.length := List.length_set
        have hbody_in : code.length ≤ bodyPc ∧ bodyPc < code₂.length := by
          rcases rsub.entry_in with rfl | ⟨a, b⟩
          · exact ⟨Nat.le_refl _, by omega⟩
          · simp at a; exact ⟨by omega, b⟩
        have hfork_op : code₃[code.length]? = some (makeFork greedy bodyPc next) := by
          simp [code₃, show code.length < code₂.length by omega]
        have hne_plus : code.length ≠ next := by omega
        have hout_sub : ¬ ((code ++ [RawInst.fail]).length ≤ next ∧ next < code₂.length) := by
          simp; omega
        have hcl_sub3 : ∀ i inst, (code ++ [RawInst.fail]).length ≤ i → i < code₂.length →
            code₃[i]? = some inst →
            inst.TargetsIn (code ++ [RawInst.fail]).length code₂.length code.length := by
          intro i inst h1' h2' hget
          simp at h1'
          rw [List.getElem?_set_ne (by omega)] at hget
          exact region_closed rsub i inst (by simp; omega) h2' hget
        have hsub3_iff : ∀ u v, (∃ n, Reach code₃ p code.length bodyPc u v n) ↔ evalBody p sub u v := by
          intro u v
          have hagree : ∀ i, (code ++ [RawInst.fail]).length ≤ i → i < code₂.length → code₃[i]? = code₂[i]? := by
            intro i h1' _; simp at h1'; exact List.getElem?_set_ne (by omega)
          have hiff : (∃ n, Reach code₃ p code.length bodyPc u v n) ↔
              (∃ n, Reach code₂ p code.length bodyPc u v n) := by
            constructor
            · rintro ⟨n, hr⟩
              exact ⟨n, reach_region_congr rsub.entry_in hcl_sub3 (fun i h1' h2' => (hagree i h1' h2').symm) hr⟩
            · rintro ⟨n, hr⟩
              exact ⟨n, reach_region_congr rsub.entry_in (region_closed rsub) hagree hr⟩
          rw [hiff]
          have h := ih (code ++ [RawInst.fail]) code.length (by simp) u v
          rw [hsub] at h; exact h
        have hplus_fwd : ∀ n u v, Reach code₃ p next code.length u v n → Star (evalBody p sub) u v := by
          intro n
          induction n using Nat.strongRecOn with
          | ind n ihn =>
            intro u v hr
            have hcase : ∃ m < n, Reach code₃ p next bodyPc u v m ∨ Reach code₃ p next next u v m := by
              cases greedy
              · simp only [makeFork] at hfork_op
                obtain ⟨m, hlt, hr' | hr'⟩ := reach_fork_inv hne_plus hfork_op hr
                · exact ⟨m, hlt, Or.inr hr'⟩
                · exact ⟨m, hlt, Or.inl hr'⟩
              · simp only [makeFork] at hfork_op
                exact reach_fork_inv hne_plus hfork_op hr
            obtain ⟨m, hlt, hr' | hr'⟩ := hcase
            · obtain ⟨w, n₁, n₂, hsum, r₁', r₂'⟩ := reach_split_region rsub.entry_in hout_sub hcl_sub3 hr'
              exact Repeat.prepend ((hsub3_iff u w).mp ⟨n₁, r₁'⟩) (ihn n₂ (by omega) w v r₂')
            · have heq := reach_done_iff.mp ⟨m, hr'⟩
              subst heq; exact .zero
        have hplus_bwd : ∀ u v, Star (evalBody p sub) u v → ∃ n, Reach code₃ p next code.length u v n := by
          intro u v hst
          obtain ⟨k, hsteps⟩ := (Repeat.iterate (evalBody p sub) u v).mp hst
          clear hst
          induction k generalizing u with
          | zero =>
            cases (show u = v from hsteps)
            cases greedy
            · exact ⟨1, .fork hne_plus hfork_op (Or.inl rfl) .done⟩
            · exact ⟨1, .fork hne_plus hfork_op (Or.inr rfl) .done⟩
          | succ k ihk =>
            obtain ⟨w, hrel, hrest⟩ := hsteps
            obtain ⟨n₁, r₁'⟩ := (hsub3_iff u w).mpr hrel
            obtain ⟨n₂, r₂'⟩ := ihk w hrest
            have hcomp := reach_compose_region rsub.entry_in hout_sub hcl_sub3 r₁' r₂'
            cases greedy
            · exact ⟨n₁ + n₂ + 1, .fork hne_plus hfork_op (Or.inr rfl) hcomp⟩
            · exact ⟨n₁ + n₂ + 1, .fork hne_plus hfork_op (Or.inl rfl) hcomp⟩
        have hbody3_iff : ∀ u v, (∃ n, Reach code₃ p next bodyPc u v n) ↔
            ∃ k, 1 ≤ k ∧ Repeat.steps (evalBody p sub) k u v := by
          intro u v
          constructor
          · rintro ⟨n, hr⟩
            obtain ⟨w, n₁, n₂, _, r₁', r₂'⟩ := reach_split_region rsub.entry_in hout_sub hcl_sub3 hr
            have hrel := (hsub3_iff u w).mp ⟨n₁, r₁'⟩
            obtain ⟨k, hsteps⟩ := (Repeat.iterate _ _ _).mp (hplus_fwd n₂ w v r₂')
            exact ⟨k + 1, by omega, ⟨w, hrel, hsteps⟩⟩
          · rintro ⟨k, hk, hsteps⟩
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
            obtain ⟨w, hrel, hrest⟩ := hsteps
            obtain ⟨n₁, r₁'⟩ := (hsub3_iff u w).mpr hrel
            obtain ⟨n₂, r₂'⟩ := hplus_bwd w v ((Repeat.iterate _ _ _).mpr ⟨m, hrest⟩)
            exact ⟨n₁ + n₂, reach_compose_region rsub.entry_in hout_sub hcl_sub3 r₁' r₂'⟩
        have r3 : Region code code₃ bodyPc next sub.captures := by
          have hft : (makeFork greedy bodyPc next).TargetsIn code.length code₃.length next := by
            have hb : bodyPc = next ∨ (code.length ≤ bodyPc ∧ bodyPc < code₃.length) :=
              Or.inr ⟨hbody_in.1, by omega⟩
            cases greedy <;> simp only [makeFork, RawInst.TargetsIn]
            · exact ⟨Or.inl rfl, hb⟩
            · exact ⟨hb, Or.inl rfl⟩
          refine ⟨by omega, ?_, Or.inr ⟨hbody_in.1, by omega⟩, ?_⟩
          · intro i hi
            rw [List.getElem?_set_ne (by omega), rsub.prefix_eq i (by simp; omega)]
            exact List.getElem?_append_left hi
          · intro i hi hge
            by_cases heq : i = code.length
            · subst heq
              have hget : code₃[code.length]'hi = makeFork greedy bodyPc next := by simp [code₃]
              rw [hget]
              exact ⟨hft, by cases greedy <;> trivial, by cases greedy <;> trivial⟩
            · have hlt₂ : i < code₂.length := by omega
              have hget : code₃[i]'hi = code₂[i]'hlt₂ := List.getElem_set_ne (by omega) hi
              rw [hget]
              have ⟨t, vb, vs⟩ := rsub.insts_ok i hlt₂ (by simp; omega)
              have t' : (code₂[i]'hlt₂).TargetsIn code.length code₃.length next :=
                (t.mono (by simp : code.length ≤ (code ++ [RawInst.fail]).length)
                  (by omega : code₂.length ≤ code₃.length)).redirect
                  (Or.inr ⟨Nat.le_refl _, by omega⟩)
              exact ⟨t', vb, vs⟩
        cases hmin : (min == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmin_pos : 1 ≤ min := by simp at hmin; omega
          have rmand := compileMandatory_region_aux hreg code₃ bodyPc (min - 1)
          have hout : ¬ (code₃.length ≤ next ∧ next < (compileMandatory (compileExpr · sub ·) code₃ bodyPc (min - 1)).1.length) := by
            have := r3.len_le; omega
          have hbody_fin : ∀ u v,
              (∃ n, Reach (compileMandatory (compileExpr · sub ·) code₃ bodyPc (min - 1)).1 p next bodyPc u v n) ↔
              ∃ k, 1 ≤ k ∧ Repeat.steps (evalBody p sub) k u v := fun u v => by
            rw [reach_append_iff r3 rmand.prefix_eq, hbody3_iff]
          have hmand_iff : ∀ u v,
              (∃ n, Reach (compileMandatory (compileExpr · sub ·) code₃ bodyPc (min - 1)).1 p bodyPc
                (compileMandatory (compileExpr · sub ·) code₃ bodyPc (min - 1)).2 u v n) ↔
              Repeat.steps (evalBody p sub) (min - 1) u v := fun u v =>
            compileMandatory_reach hreg (fun c n hn => ih c n hn) code₃ bodyPc (min - 1) (by omega) u v
          constructor
          · rintro ⟨n, hr⟩
            obtain ⟨u, n₁, n₂, _, r₁', r₂'⟩ := reach_split_region rmand.entry_in hout (region_closed rmand) hr
            have hst1 := (hmand_iff x u).mp ⟨n₁, r₁'⟩
            obtain ⟨k, hk, hst2⟩ := (hbody_fin u y).mp ⟨n₂, r₂'⟩
            exact ⟨(min - 1) + k, by omega, (fun _ h => by cases h),
              (Repeat.add _ _ _ _ _).mpr ⟨u, hst1, hst2⟩⟩
          · rintro ⟨k, hle, _, hst⟩
            have hdecomp : k = (min - 1) + (k - (min - 1)) := by omega
            rw [hdecomp] at hst
            obtain ⟨u, hst1, hst2⟩ := (Repeat.add _ _ _ _ _).mp hst
            obtain ⟨n₁, r₁'⟩ := (hmand_iff x u).mpr hst1
            obtain ⟨n₂, r₂'⟩ := (hbody_fin u y).mpr ⟨k - (min - 1), by omega, hst2⟩
            exact ⟨n₁ + n₂, reach_compose_region rmand.entry_in hout (region_closed rmand) r₁' r₂'⟩
        · simp only [↓reduceIte]
          have hmin0 : min = 0 := by simpa using hmin
          subst hmin0
          have hne_ent : code₃.length ≠ next := by have := r3.len_le; omega
          have hop_ent : (code₃ ++ [makeFork greedy bodyPc next])[code₃.length]? =
              some (makeFork greedy bodyPc next) := by simp
          have hbody_app : (∃ n, Reach (code₃ ++ [makeFork greedy bodyPc next]) p next bodyPc x y n) ↔
              ∃ k, 1 ≤ k ∧ Repeat.steps (evalBody p sub) k x y := by
            rw [reach_append_iff r3 (fun i hi => List.getElem?_append_left hi), hbody3_iff]
          constructor
          · rintro ⟨n, hr⟩
            have hcase : ∃ m < n,
                Reach (code₃ ++ [makeFork greedy bodyPc next]) p next bodyPc x y m ∨
                Reach (code₃ ++ [makeFork greedy bodyPc next]) p next next x y m := by
              cases greedy
              · simp only [makeFork] at hop_ent
                obtain ⟨m, hlt, hr' | hr'⟩ := reach_fork_inv hne_ent hop_ent hr
                · exact ⟨m, hlt, Or.inr hr'⟩
                · exact ⟨m, hlt, Or.inl hr'⟩
              · simp only [makeFork] at hop_ent
                exact reach_fork_inv hne_ent hop_ent hr
            obtain ⟨m, _, hr' | hr'⟩ := hcase
            · obtain ⟨k, _, hst⟩ := hbody_app.mp ⟨m, hr'⟩
              exact ⟨k, Nat.zero_le _, (fun _ h => by cases h), hst⟩
            · have heq := reach_done_iff.mp ⟨m, hr'⟩
              subst heq
              exact ⟨0, Nat.zero_le _, (fun _ h => by cases h), rfl⟩
          · rintro ⟨k, _, _, hst⟩
            cases k with
            | zero =>
              cases (show x = y from hst)
              cases greedy
              · exact ⟨1, .fork hne_ent hop_ent (Or.inl rfl) .done⟩
              · exact ⟨1, .fork hne_ent hop_ent (Or.inr rfl) .done⟩
            | succ m =>
              obtain ⟨n, hr⟩ := hbody_app.mpr ⟨m + 1, by omega, hst⟩
              cases greedy
              · exact ⟨n + 1, .fork hne_ent hop_ent (Or.inr rfl) hr⟩
              · exact ⟨n + 1, .fork hne_ent hop_ent (Or.inl rfl) hr⟩

/-! ## 4. Bridge Between `Reach`, `TDFA.Language.Hit`, and `Predicate.Search` -/

private theorem toInst_inv {n : Nat} {inst : RawInst} {ht : inst.TargetsLt n}
    {rinst : Regex.Inst n} (h : inst.toInst n ht = rinst) :
    match rinst with
    | .fail => inst = .fail
    | .accept => inst = .accept
    | .fork a b => inst = .fork a.val b.val
    | .beginPath d => inst = .beginPath d.val
    | .endPath d => inst = .endPath d.val
    | .save s d => inst = .save s d.val
    | .byte lo hi d => inst = .byte lo hi d.val := by
  cases inst <;> cases rinst <;> simp [RawInst.toInst] at h
  · rfl
  · rfl
  · rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl
  · subst h; rfl
  · subst h; rfl
  · rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl
  · rcases h with ⟨h1, h2, h3⟩; subst h1; subst h2; subst h3; rfl

private theorem compileProgram_code_inv {e : CoreExpr} {q : Fin (compileProgram e).size}
    {rinst : Regex.Inst (compileProgram e).size}
    (op : (compileProgram e).code q = rinst) :
    (compileRaw e).1[q.val]? = some (match rinst with
      | .fail => .fail
      | .accept => .accept
      | .fork a b => .fork a.val b.val
      | .beginPath d => .beginPath d.val
      | .endPath d => .endPath d.val
      | .save s d => .save s d.val
      | .byte lo hi d => .byte lo hi d.val) := by
  have hget : (compileRaw e).1[q.val]? = some (compileRaw e).1[q.val] :=
    List.getElem?_eq_getElem q.isLt
  obtain ⟨ht, hrc⟩ := compileProgram_code_eq e q hget
  have hinv := toInst_inv (hrc.symm.trans op)
  rw [hget]; congr 1
  cases rinst <;> exact hinv

private theorem star_anyByte_to_prefix {p u v : Path128}
    (h : Star (label p anyByte) u v) : ∃ s, u ++ s = v := by
  induction h with
  | zero => exact ⟨[], by simp⟩
  | more _ last ih =>
    obtain ⟨s, hs⟩ := ih
    rcases last with ⟨_, _, _, heps⟩ | ⟨b, _, rfl, _⟩
    · simp [ClosureProof.enabled] at heps
    · exact ⟨s ++ [b], by simp [← hs]⟩

private theorem star_anyByte_of_prefix {p u s : Path128} (h : u ++ s = p) :
    Star (label p anyByte) u p := by
  induction s generalizing u with
  | nil => simp at h; subst h; exact .zero
  | cons b bs ih =>
    have hne : u ≠ p := by
      rintro rfl
      have hlen := congrArg List.length h
      simp at hlen
    have hstep : label p anyByte u (u ++ [b]) := Or.inr ⟨b, hne, rfl, BitProof.all b⟩
    exact Repeat.prepend hstep (ih (by simpa using h))

private theorem star_anyByte_from_nil {p x s : Path128} (h : x ++ s = p) :
    Star (label p anyByte) [] x := by
  induction x using List.reverseRecOn generalizing s with
  | nil => exact .zero
  | append_singleton xs b ih =>
    have hne : xs ≠ p := by
      rintro rfl
      have hlen := congrArg List.length h
      simp at hlen
    have hstep : label p anyByte xs (xs ++ [b]) := Or.inr ⟨b, hne, rfl, BitProof.all b⟩
    exact .more (ih (s := b :: s) (by simpa using h)) hstep

private theorem reach_to_hit {e : CoreExpr} {p : Path128} {q n : Nat}
    {x y tail : Path128} (hq : q < (compileProgram e).size)
    (hr : Reach (compileRaw e).1 p 0 q x y n) (htail : y ++ tail = p) :
    ∃ mid, x ++ mid = y ∧ ∃ m, Hit (compileProgram e) ⟨q, hq⟩ x.length (bytes (mid ++ tail)) m := by
  induction hr with
  | done =>
    have h0 : (compileRaw e).1[0]? = some .accept := (compileRaw_wf e).2.2.1
    obtain ⟨_, hrc⟩ := compileProgram_code_eq e ⟨0, hq⟩ h0
    exact ⟨[], by simp, 1, .accept hrc⟩
  | @fork q a b d x y n hne op side next ih =>
    obtain ⟨ht, hrc⟩ := compileProgram_code_eq e ⟨q, hq⟩ op
    have hd : d < (compileProgram e).size := by rcases side with rfl | rfl; exact ht.1; exact ht.2
    obtain ⟨mid, hmid, m, hhit⟩ := ih hd htail
    have hside : (⟨d, hd⟩ : Fin _) = ⟨a, ht.1⟩ ∨ (⟨d, hd⟩ : Fin _) = ⟨b, ht.2⟩ := by
      rcases side with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
    exact ⟨mid, hmid, m + 1, .fork hrc hside hhit⟩
  | @save q s d x y n hne op next ih =>
    obtain ⟨ht, hrc⟩ := compileProgram_code_eq e ⟨q, hq⟩ op
    obtain ⟨mid, hmid, m, hhit⟩ := ih ht htail
    exact ⟨mid, hmid, m + 1, .save hrc hhit⟩
  | @start q d y n hne op next ih =>
    obtain ⟨ht, hrc⟩ := compileProgram_code_eq e ⟨q, hq⟩ op
    obtain ⟨mid, hmid, m, hhit⟩ := ih ht htail
    exact ⟨mid, hmid, m + 1, .start hrc hhit⟩
  | @stop q d y n hne op next ih =>
    obtain ⟨ht, hrc⟩ := compileProgram_code_eq e ⟨q, hq⟩ op
    obtain ⟨mid, hmid, m, hhit⟩ := ih ht htail
    have hlen : p.length + mid.length + tail.length = p.length := by
      have h1 := congrArg List.length hmid
      have h2 := congrArg List.length htail
      simp at h1 h2; omega
    have hmid0 : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
    have htail0 : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hmid0; subst htail0
    exact ⟨[], by simpa using hmid, m + 1, .stop hrc (by simpa [bytes] using hhit)⟩
  | @byte q lo hi d x y n b hne op hneP htest next ih =>
    obtain ⟨ht, hrc⟩ := compileProgram_code_eq e ⟨q, hq⟩ op
    obtain ⟨mid, hmid, m, hhit⟩ := ih ht htail
    refine ⟨b :: mid, by simpa using hmid, m + 1, ?_⟩
    simp only [List.cons_append, bytes, List.map_cons]
    have hlen : (x ++ [b]).length = x.length + 1 := by simp
    rw [hlen] at hhit
    exact .byte hrc htest hhit

private theorem ne_zero_of_get_ne_accept {e : CoreExpr} {i : Nat} {inst : RawInst}
    (hget : (compileRaw e).1[i]? = some inst) (hne : inst ≠ .accept) : i ≠ 0 := by
  intro h0
  subst h0
  have hacc := (compileRaw_wf e).2.2.1
  rw [hget] at hacc
  exact hne (Option.some.inj hacc)

private theorem hit_to_reach {e : CoreExpr} {p : Path128} {q : Fin (compileProgram e).size}
    {x rest : Path128} {n : Nat}
    (hhit : Hit (compileProgram e) q x.length (bytes rest) n) (hsplit : x ++ rest = p) :
    ∃ y tail, y ++ tail = p ∧ ∃ m, Reach (compileRaw e).1 p 0 q.val x y m := by
  generalize hpos : x.length = pos at hhit
  generalize hbytes : bytes rest = bs at hhit
  induction hhit generalizing x rest with
  | @accept q' _ _ op =>
    have hq0 : q'.val = 0 := (compileRaw_accept_iff e q'.val).mp (compileProgram_code_inv op)
    rw [hq0]
    exact ⟨x, rest, hsplit, 0, .done⟩
  | @fork q' a b d _ _ _ op side _ ih =>
    have hfork := compileProgram_code_inv op
    have hne := ne_zero_of_get_ne_accept hfork (by simp)
    obtain ⟨y, tail, htail, m, hr⟩ := ih hsplit hpos hbytes
    have hside : d.val = a.val ∨ d.val = b.val := by
      rcases side with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
    exact ⟨y, tail, htail, m + 1, .fork hne hfork hside hr⟩
  | @save q' d s _ _ _ op _ ih =>
    have hsave := compileProgram_code_inv op
    have hne := ne_zero_of_get_ne_accept hsave (by simp)
    obtain ⟨y, tail, htail, m, hr⟩ := ih hsplit hpos hbytes
    exact ⟨y, tail, htail, m + 1, .save hne hsave hr⟩
  | @start q' d _ _ op _ ih =>
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero hpos
    subst hx0
    have hst := compileProgram_code_inv op
    have hne := ne_zero_of_get_ne_accept hst (by simp)
    obtain ⟨y, tail, htail, m, hr⟩ := ih hsplit rfl hbytes
    exact ⟨y, tail, htail, m + 1, .start hne hst hr⟩
  | @stop q' d _ _ op _ ih =>
    have hrest0 : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp [bytes] at hbytes
    subst hrest0
    have hxp : x = p := by simpa using hsplit
    subst hxp
    have hsp := compileProgram_code_inv op
    have hne := ne_zero_of_get_ne_accept hsp (by simp)
    obtain ⟨y, tail, htail, m, hr⟩ := ih hsplit hpos rfl
    exact ⟨y, tail, htail, m + 1, .stop hne hsp hr⟩
  | @byte q' d _ b' bs' _ lo hi op htest _ ih =>
    cases rest with
    | nil => simp [bytes] at hbytes
    | cons b rs =>
      simp only [bytes, List.map_cons, List.cons.injEq] at hbytes
      rcases hbytes with ⟨hb_eq, hbs_eq⟩
      have hby := compileProgram_code_inv op
      have hne := ne_zero_of_get_ne_accept hby (by simp)
      have hneP : x ≠ p := by
        rintro rfl
        have hlen := congrArg List.length hsplit
        simp at hlen
      have hsplit' : (x ++ [b]) ++ rs = p := by simpa [List.append_assoc] using hsplit
      have hlen' : (x ++ [b]).length = x.length + 1 := by simp
      obtain ⟨y, tail, htail, m, hr⟩ := ih hsplit' (by omega) hbs_eq
      exact ⟨y, tail, htail, m + 1, .byte hne hby hneP (hb_eq ▸ htest) hr⟩

private theorem compileRaw_reach_iff (e : CoreExpr) (p : Path128) (x y : Path128) :
    (∃ n, Reach (compileRaw e).1 p 0 (compileRaw e).2 x y n) ↔ evalBody p e x y := by
  simp only [compileRaw]
  cases h1 : compileExpr [RawInst.accept, RawInst.save 1 0] e 1 with
  | mk code₁ body =>
    have r1 := compileExpr_region [RawInst.accept, RawInst.save 1 0] e 1
    rw [h1] at r1; dsimp only at r1
    have hlen₁ : 2 ≤ code₁.length := r1.len_le
    have hop_open : (code₁ ++ [RawInst.save 0 body])[code₁.length]? = some (.save 0 body) := by simp
    have hop_close : (code₁ ++ [RawInst.save 0 body])[1]? = some (.save 1 0) := by
      rw [List.getElem?_append_left (by omega), r1.prefix_eq 1 (by simp)]; rfl
    have hne_open : code₁.length ≠ 0 := by omega
    have hne_close : (1 : Nat) ≠ 0 := by omega
    have hout : ¬ (([RawInst.accept, RawInst.save 1 0] : List RawInst).length ≤ 0 ∧ 0 < code₁.length) := by
      simp
    have hcl : ∀ i inst, 2 ≤ i → i < code₁.length →
        (code₁ ++ [RawInst.save 0 body])[i]? = some inst → inst.TargetsIn 2 code₁.length 1 := by
      intro i inst h1' h2' hget
      rw [List.getElem?_append_left h2'] at hget
      exact region_closed r1 i inst h1' h2' hget
    have hbody_iff : ∀ u v, (∃ n, Reach (code₁ ++ [RawInst.save 0 body]) p 1 body u v n) ↔ evalBody p e u v :=
      fun u v => by
        rw [reach_append_iff r1 (fun i hi => List.getElem?_append_left hi)]
        have h := compileExpr_reach [RawInst.accept, RawInst.save 1 0] e 1 (by simp) p u v
        rw [h1] at h; exact h
    have hclose_iff : ∀ u v, (∃ n, Reach (code₁ ++ [RawInst.save 0 body]) p 0 1 u v n) ↔ u = v := by
      intro u v
      constructor
      · rintro ⟨n, hr⟩
        obtain ⟨m, _, hr'⟩ := reach_save_inv hne_close hop_close hr
        exact reach_done_iff.mp ⟨m, hr'⟩
      · rintro rfl; exact ⟨1, .save hne_close hop_close .done⟩
    constructor
    · rintro ⟨n, hr⟩
      obtain ⟨m, _, hr'⟩ := reach_save_inv hne_open hop_open hr
      obtain ⟨u, n₁, n₂, _, r₁', r₂'⟩ := reach_split_region r1.entry_in hout hcl hr'
      have heq := (hclose_iff u y).mp ⟨n₂, r₂'⟩
      subst heq
      exact (hbody_iff x u).mp ⟨n₁, r₁'⟩
    · intro hev
      obtain ⟨n₁, r₁'⟩ := (hbody_iff x y).mpr hev
      obtain ⟨n₂, r₂'⟩ := (hclose_iff y y).mpr rfl
      exact ⟨n₁ + n₂ + 1, .save hne_open hop_open (reach_compose_region r1.entry_in hout hcl r₁' r₂')⟩

/-- Universal recognition equivalence: for every `CoreExpr` `e` and every
    canonical path `p`, the capture bytecode `compileProgram e` matches `p`
    if and only if the recognition automaton for `eraseBody e` matches `p`. -/
theorem compile_recognizes (e : CoreExpr) (p : Path128) :
    (Regex.search (compileProgram e) (bytes p)).isSome = true ↔
      Predicate.Search (label p anyByte) (evalBody p e) [] p := by
  rw [Language.search_iff]
  constructor
  · rintro ⟨i, hle, n, hhit⟩
    have hi : i ≤ p.length := by simpa [bytes] using hle
    have hsplit : p.take i ++ p.drop i = p := List.take_append_drop i p
    have hlen : (p.take i).length = i := by simp [Nat.min_eq_left hi]
    have hdrop : (bytes p).drop i = bytes (p.drop i) := by simp [bytes, List.map_drop]
    rw [hdrop] at hhit
    have hhit' : Hit (compileProgram e) (compileProgram e).entry (p.take i).length (bytes (p.drop i)) n := by
      rwa [hlen]
    obtain ⟨y, tail, htail, m, hr⟩ := hit_to_reach hhit' hsplit
    refine ⟨p.take i, y, star_anyByte_from_nil hsplit,
      (compileRaw_reach_iff e p _ _).mp ⟨m, hr⟩,
      star_anyByte_of_prefix htail⟩
  · rintro ⟨x, y, _, hev, hpost⟩
    obtain ⟨m, hr⟩ := (compileRaw_reach_iff e p x y).mpr hev
    obtain ⟨tail, htail⟩ := star_anyByte_to_prefix hpost
    obtain ⟨mid, hmid, n, hhit⟩ := reach_to_hit (compileProgram e).entry.isLt hr htail
    have hsplit : x ++ (mid ++ tail) = p := by rw [← List.append_assoc, hmid, htail]
    have hle : x.length ≤ (bytes p).length := by
      have hlen := congrArg List.length hsplit
      simp [bytes] at hlen ⊢; omega
    have hdrop : (bytes p).drop x.length = bytes (mid ++ tail) := by
      rw [← hsplit]; simp [bytes, List.drop_left']
    exact ⟨x.length, hle, n, by rwa [hdrop]⟩

/-- Plugs any `CoreExpr` directly into `HostProof.MainCall` without requiring
    a per-pattern `NumberedProof.Layout` or `AlgebraProof.Equivalent` proof. -/
theorem compile_main {s t : AllocationProof.Adj} {v : Usize} {e : CoreExpr} {gs : List Nat}
    (pred : HostProof.PredicateCall s v (eraseBody e) t) :
    HostProof.MainCall s (.pattern (compileProgram e) gs) v t :=
  HostProof.MainCall.direct pred (compile_recognizes e)

#print axioms accepts_u128OfNat
#print axioms compileExpr_reach
#print axioms compile_recognizes
#print axioms compile_main
end GateStudy.PatternRecognize
