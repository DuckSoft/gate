import Shared.Writer

open Aeneas Aeneas.Std generator
open GateStudy.Loops
open GateStudy.Spec.IAP
namespace GateStudy.EmitterProof

/-- Decode the typed Rust IR produced by `resolve::all` into the independent
    Lean policy model. -/
def decodeAtom : resolved.ResolvedAtom → Policy.Atom
  | .Subject v => .subject (decode v)
  | .Member slot v => .member slot.val (decode v)

def decodeExpr : resolved.ResolvedExpr → Policy.Expr
  | .Atom a => .atom (decodeAtom a)
  | .Both l r => .both (decodeExpr l) (decodeExpr r)
  | .Either l r => .either (decodeExpr l) (decodeExpr r)

def decodeCondition : resolved.ResolvedCondition → Condition Policy.Expr
  | .LoginOnly => .loginOnly
  | .Require e => .require (decodeExpr e)

def decodeArm (row : resolved.ResolvedPolicy) : Native.Arm :=
  ⟨row.id.val, row.provider.val, decodeCondition row.condition⟩

theorem find_client_correct (xs : Slice resolved.Client) (key : Str)
    (present : decode key ∈ xs.val.map (decode ∘ resolved.Client.name)) :
    ∃ j : Usize, resolve.find_client writer xs key 0#usize = .ok (some j) ∧
      j.val = (xs.val.map (decode ∘ resolved.Client.name)).idxOf (decode key) := by
  have loop (i : Usize) (rest : List resolved.Client) (suffix : xs.val.drop i.val = rest)
      (mem : decode key ∈ rest.map (decode ∘ resolved.Client.name)) :
      ∃ j : Usize, resolve.find_client writer xs key i = .ok (some j) ∧
        j.val = i.val + (rest.map (decode ∘ resolved.Client.name)).idxOf (decode key) := by
    induction rest generalizing i with
    | nil => simp at mem
    | cons x rest ih =>
      have at_i : xs.val[i.val]? = some x := by
        have e : (xs.val.drop i.val)[0]? = some x := by rw [suffix]; rfl
        simpa only [List.getElem?_drop, Nat.add_zero] using e
      have inside : i.val < xs.val.length := List.getElem?_eq_some_iff.mp at_i |>.choose
      have not_ge : ¬ (i >= xs.len) := by
        intro h
        have : xs.val.length ≤ i.val := by simpa using h
        omega
      rw [resolve.find_client.eq_def]
      dsimp only
      rw [ite_eq_right not_ge, read_at at_i]
      simp only [bind_ok, same, List.map_cons, Function.comp_apply, List.idxOf_cons]
      by_cases eq : decode x.name = decode key
      · exact ⟨i, by simp [eq], by simp [eq]⟩
      obtain ⟨j, add, step⟩ := advance inside
      have more : xs.val.drop j.val = rest := by
        rw [step, ← List.drop_drop, suffix]; rfl
      have tail : decode key ∈ rest.map (decode ∘ resolved.Client.name) := by
        simpa only [List.map_cons, Function.comp_apply, List.mem_cons, Ne.symm eq, false_or] using mem
      obtain ⟨r, done, val⟩ := ih j more tail
      refine ⟨r, ?_, ?_⟩
      · simp [eq, add, done]
      · simp only [beq_iff_eq, ite_eq_right eq]; omega
  obtain ⟨j, done, val⟩ := loop 0#usize xs.val (by simp) present
  exact ⟨j, done, by simpa using val⟩

theorem find_claim_correct (xs : Slice input.Claim) (key : Str)
    (present : decode key ∈ xs.val.map (decode ∘ input.Claim.name)) :
    ∃ j : Usize, resolve.find_claim writer xs key 0#usize = .ok (some j) ∧
      j.val = (xs.val.map (decode ∘ input.Claim.name)).idxOf (decode key) := by
  have loop (i : Usize) (rest : List input.Claim) (suffix : xs.val.drop i.val = rest)
      (mem : decode key ∈ rest.map (decode ∘ input.Claim.name)) :
      ∃ j : Usize, resolve.find_claim writer xs key i = .ok (some j) ∧
        j.val = i.val + (rest.map (decode ∘ input.Claim.name)).idxOf (decode key) := by
    induction rest generalizing i with
    | nil => simp at mem
    | cons x rest ih =>
      have at_i : xs.val[i.val]? = some x := by
        have e : (xs.val.drop i.val)[0]? = some x := by rw [suffix]; rfl
        simpa only [List.getElem?_drop, Nat.add_zero] using e
      have inside : i.val < xs.val.length := List.getElem?_eq_some_iff.mp at_i |>.choose
      have not_ge : ¬ (i >= xs.len) := by
        intro h
        have : xs.val.length ≤ i.val := by simpa using h
        omega
      rw [resolve.find_claim.eq_def]
      dsimp only
      rw [ite_eq_right not_ge, read_at at_i]
      simp only [bind_ok, same, List.map_cons, Function.comp_apply, List.idxOf_cons]
      by_cases eq : decode x.name = decode key
      · exact ⟨i, by simp [eq], by simp [eq]⟩
      obtain ⟨j, add, step⟩ := advance inside
      have more : xs.val.drop j.val = rest := by
        rw [step, ← List.drop_drop, suffix]; rfl
      have tail : decode key ∈ rest.map (decode ∘ input.Claim.name) := by
        simpa only [List.map_cons, Function.comp_apply, List.mem_cons, Ne.symm eq, false_or] using mem
      obtain ⟨r, done, val⟩ := ih j more tail
      refine ⟨r, ?_, ?_⟩
      · simp [eq, add, done]
      · simp only [beq_iff_eq, ite_eq_right eq]; omega
  obtain ⟨j, done, val⟩ := loop 0#usize xs.val (by simp) present
  exact ⟨j, done, by simpa using val⟩

/-- Only the named schema declarations used by the resolver. No slot numbers appear here. -/
structure ClientData (r : resolved.Client) (c : Client) : Prop where
  registration : decode r.name = c.schema.registration
  group : r.group.map decode = c.group
  fields : r.fields.val.map (decode ∘ input.Claim.name) = c.schema.keys

end GateStudy.EmitterProof
