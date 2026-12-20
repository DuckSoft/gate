import Frontend.LoweringProof
import Tagged.WalkProgram
import Tagged.ReuseProof

/-!
# Direct 7-Instruction `WalkProgram.Tracker` & Interval Guard Bridge (Step 6b-ii)

Connects `gate-codegen/src/tagged/search.rs` directly to `Tagged.WalkProgram`
and `Tagged.ReuseProof` after replacing `regex_automata::NFA` with the unified
7-instruction `regex_ir::Program`:
- `build`: instantiates `WalkProgram.Tracker r slots` directly from any
  `r : Spec.Regex.Program` with `owner := id`, zero `Union` states, and
  singleton `Ranges.range` leaves (`aux := []`).
- `ofExtracted`: assembles the tracker from the Aeneas-extracted
  `regex_ir::compile_program` (Step 6b-ii) and `interpolate::parse` (Step 6b-i)
  via `GroupSlots.from_parse`.
- `byte_bounds`, `byte_tested_before`, `byte_tested_restrict`: verify
  `tagged/search.rs`'s `range.start <= hi && interval::restrict(range, lo, hi)`
  guard against both `WalkProgram.resolve` and `ReuseProof.Tested`.
-/

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.Contract.Pattern
open GateStudy.TDFA GateStudy.TDFA.Ordered GateStudy.IntervalProof

namespace GateStudy.ProgramTracker

/-! ## 1. Direct 1-to-1 `WalkProgram.Tracker` for 7-Instruction Bytecode -/

/-- Direct state view of a `Spec.Regex.Program` instruction (matching the
    7-arm `match self.program.code[pc]` in `tagged/search.rs::Tracker::advance`). -/
def stateOf (r : Regex.Program) (q : PC r) : WalkProgram.State r :=
  match r.code q with
  | .fail => .fail
  | .accept => .accept
  | .fork a b => .split a b
  | .beginPath d => .beginPath d
  | .endPath d => .endPath d
  | .save s d => .capture s d
  | .byte lo hi d => .bytes (fun b => if lo ≤ b ∧ b ≤ hi then some d else none)

/-- Every 7-instruction `Spec.Regex.Program` directly implements
    `WalkProgram.Tracker` with `owner := id` and no auxiliary fanout states. -/
def build (r : Regex.Program) {w : Nat} {slots : Fin w → Nat}
    (cols : GroupSlots.Build slots) : WalkProgram.Tracker r slots where
  owner := id
  state := stateOf r
  columns := cols
  entry := rfl
  layout q _ := by
    unfold stateOf
    cases op : r.code q with
    | fail => exact op
    | accept => exact op
    | fork a b => exact ⟨rfl, rfl, op⟩
    | beginPath d => exact ⟨rfl, op⟩
    | endPath d => exact ⟨rfl, op⟩
    | save s d => exact ⟨rfl, op⟩
    | byte lo hi d =>
      exact ⟨fun _ _ _ => rfl, [], WalkProgram.Ranges.range op, by simp, by simp⟩

/-- Direct action resolution of `build r cols` matches the 7-arm `inspect`
    closure in `tagged/search.rs::Tracker::advance`. -/
theorem build_code (r : Regex.Program) {w : Nat} {slots : Fin w → Nat}
    (cols : GroupSlots.Build slots) (start : Bool) (look : Option UInt8) (q : PC r) :
    (build r cols).code start look q =
      match r.code q with
      | .fail => .Skip
      | .accept => .Accept
      | .fork a b => .Split a b
      | .beginPath d => if start then .Jump d else .Skip
      | .endPath d => if look.isNone then .Jump d else .Skip
      | .save s d => match cols.index s with
        | none => .Jump d
        | some j => .Write d j
      | .byte lo hi d => match look with
        | none => .Skip
        | some b => if lo ≤ b ∧ b ≤ hi then .Consume d else .Skip := by
  simp only [WalkProgram.Tracker.code, build, stateOf]
  cases op : r.code q <;> simp only [WalkProgram.resolve]
  case save => rfl
  case byte lo hi d =>
    cases look with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      by_cases h : lo ≤ b ∧ b ≤ hi <;> simp [h]

/-- Assemble the `WalkProgram.Tracker` from both extracted Step 6b components:
    `regex_ir::compile_program` (producing `compileProgram (decodeExpr e)`) and
    `interpolate::parse` (connected to `GroupSlots.scan` via `GroupSlots.from_parse`). -/
def ofExtracted (e : regex_ir.CoreExpr) {limit : Usize} {prog : regex_ir.Program}
    (_ : regex_ir.compile_program e limit = .ok (some prog))
    {name_bytes : Slice U8} {name_spans : Slice (Option (Usize × Usize))}
    {bytes : Slice U8} {out : interpolate.RawTemplate}
    (hvalid : TemplateProof.SpansValid name_bytes name_spans)
    (hparse : interpolate.parse name_bytes name_spans bytes = .ok out)
    {w : Nat} {slots : Fin w → Nat} {index : GroupSlots.Index}
    (hpairs : GroupSlots.Pairs (out.groups.val.map UScalar.val) index)
    (hlayout : List.ofFn slots = endpoints (out.groups.val.map UScalar.val)) :
    WalkProgram.Tracker (compileProgram (LoweringProof.decodeExpr e)) slots :=
  have hscan := GroupSlots.from_parse name_bytes name_spans bytes hvalid out hparse
  build (compileProgram (LoweringProof.decodeExpr e))
    { count := name_spans.val.length
      refs := Contract.Template.refs
        (TemplateProof.decodeNames name_bytes name_spans)
        (TemplateProof.sliceBytes bytes)
      index := index
      pairs := hscan ▸ hpairs
      layout := hscan ▸ hlayout }

/-! ## 2. Byte-Interval Guard Verification (`tagged/search.rs`) -/

private theorem toInst_byte_valid {n : Nat} {inst : RawInst} {ht : inst.TargetsLt n}
    {lo hi : UInt8} {d : Fin n} (hvb : inst.ValidByte) (h : inst.toInst n ht = .byte lo hi d) :
    lo.toNat ≤ hi.toNat ∧ hi.toNat < 128 := by
  cases inst <;> simp [RawInst.toInst] at h
  rcases h with ⟨rfl, rfl, _⟩
  exact hvb

/-- Every `byte` instruction in `compileProgram e` has ordered ASCII bounds
    `lo ≤ hi < 128`, discharging `IntervalProof.sparse`'s `ordered` premise. -/
theorem byte_bounds (e : CoreExpr) {q : PC (compileProgram e)} {lo hi : UInt8}
    {d : PC (compileProgram e)} (op : (compileProgram e).code q = .byte lo hi d) :
    lo.toNat ≤ hi.toNat ∧ hi.toNat < 128 := by
  have hwf := (compileRaw_wf e).2.2.2.2 q.val q.isLt
  have hget : (compileRaw e).1[q.val]? = some (compileRaw e).1[q.val] :=
    List.getElem?_eq_getElem q.isLt
  obtain ⟨ht, hrc⟩ := PatternPairing.compileProgram_code_eq e q hget
  exact toInst_byte_valid hwf.2 (hrc.symm.trans op)

/-- When `range.start > hi`, `tagged/search.rs` skips without calling `restrict`;
    the representative byte is strictly past `hi` and `ReuseProof.Tested.before` holds. -/
theorem byte_tested_before {a final : Window} {lo hi : U8}
    (hskip : ¬ (a.start.val ≤ hi.val)) (retained : Narrows a final) :
    ReuseProof.Tested final (UInt8.ofNat lo.val) (UInt8.ofNat hi.val) := by
  apply ReuseProof.Tested.before
  have hhi : hi.val < 256 := hi.hBounds
  have hstart : final.start.val = a.start.val := congrArg UScalar.val retained.1
  have hto : (UInt8.ofNat hi.val).toNat = hi.val := by simp [Nat.mod_eq_of_lt hhi]
  omega

/-- When `range.start ≤ hi` and `lo ≤ hi`, `interval::restrict` narrows the
    window, satisfies `ReuseProof.Tested.candidate`, and its boolean answer
    matches `lo ≤ first ∧ first ≤ hi`. -/
theorem byte_tested_restrict {a b final : Window} {lo hi : U8} {hit : Bool}
    (ordered : lo.val ≤ hi.val) (eligible : a.start.val ≤ hi.val)
    (room : a.start.val < a.end.val)
    (run : interval.restrict a lo hi = .ok (hit, b))
    (retained : Narrows b final) :
    ReuseProof.Tested final (UInt8.ofNat lo.val) (UInt8.ofNat hi.val) ∧
    (hit = true ↔ UInt8.ofNat lo.val ≤ UInt8.ofNat a.start.val ∧
      UInt8.ofNat a.start.val ≤ UInt8.ofNat hi.val) := by
  have hlo : lo.val < 256 := lo.hBounds
  have hhi : hi.val < 256 := hi.hBounds
  have hst : a.start.val < 256 := a.start.hBounds
  have hsp := IntervalProof.sparse ordered room eligible run
  refine ⟨ReuseProof.Tested.candidate a b lo hi hit
    (by simp [Nat.mod_eq_of_lt hlo]) (by simp [Nat.mod_eq_of_lt hhi])
    ordered eligible room run retained, ?_⟩
  have hstart : b.start.val = a.start.val := congrArg UScalar.val hsp.1.1
  have hcov : Covers b a.start.val := by
    unfold Covers
    rw [hstart]
    exact ⟨Nat.le_refl _, by rw [← hstart]; exact hsp.1.2.1⟩
  have hres := (hsp.2 a.start.val hcov).2
  have hlo_eq : (UInt8.ofNat lo.val).toNat = lo.val := by simp [Nat.mod_eq_of_lt hlo]
  have hhi_eq : (UInt8.ofNat hi.val).toNat = hi.val := by simp [Nat.mod_eq_of_lt hhi]
  have hst_eq : (UInt8.ofNat a.start.val).toNat = a.start.val := by simp [Nat.mod_eq_of_lt hst]
  simp only [UInt8.le_iff_toNat_le, hlo_eq, hhi_eq, hst_eq]
  constructor
  · intro h; exact ⟨hres.mp h, eligible⟩
  · rintro ⟨h1, _⟩; exact hres.mpr h1

#print axioms build_code
#print axioms ofExtracted
#print axioms byte_bounds
#print axioms byte_tested_before
#print axioms byte_tested_restrict
end GateStudy.ProgramTracker
