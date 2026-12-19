import IAP.Writer

open Aeneas Aeneas.Std generator
open GateStudy.Loops
namespace GateStudy.EmitterProof

/-- The same extracted loop resolves a provider and a claim field. -/
theorem index_correct {T : Type} (nm : emitter.Named T) (field : T → Str)
    (accessor : ∀ x, nm.«name» x = .ok (field x)) (xs : Slice T) (key : Str)
    (present : decode key ∈ xs.val.map (decode ∘ field)) :
    ∃ j : Usize, emitter.index writer nm xs key = .ok j ∧
      j.val = (xs.val.map (decode ∘ field)).idxOf (decode key) := by
  have loop (i : Usize) (rest : List T) (suffix : xs.val.drop i.val = rest)
      (mem : decode key ∈ rest.map (decode ∘ field)) :
      ∃ j : Usize, emitter.index_loop writer nm xs key i = .ok j ∧
        j.val = i.val + (rest.map (decode ∘ field)).idxOf (decode key) := by
    induction rest generalizing i with
    | nil => simp at mem
    | cons x rest ih =>
      have at_i : xs.val[i.val]? = some x := by
        have e : (xs.val.drop i.val)[0]? = some x := by rw [suffix]; rfl
        simpa only [List.getElem?_drop, Nat.add_zero] using e
      have inside : i.val < xs.val.length := List.getElem?_eq_some_iff.mp at_i |>.choose
      have lt : i < xs.len := by simpa using inside
      rw [emitter.index_loop.eq_def]
      dsimp only
      rw [ite_eq_left lt, read_at at_i]
      simp only [bind_ok, accessor, same, List.map_cons, Function.comp_apply, List.idxOf_cons]
      by_cases eq : decode (field x) = decode key
      · exact ⟨i, by simp [eq], by simp [eq]⟩
      obtain ⟨j, add, step⟩ := advance inside
      have more : xs.val.drop j.val = rest := by
        rw [step, ← List.drop_drop, suffix]
        rfl
      have tail : decode key ∈ rest.map (decode ∘ field) := by
        simpa only [List.map_cons, Function.comp_apply, List.mem_cons, Ne.symm eq, false_or] using mem
      obtain ⟨r, done, val⟩ := ih j more tail
      refine ⟨r, ?_, ?_⟩
      · simp [eq, add, done]
      · simp only [beq_iff_eq, ite_eq_right eq]; omega
  obtain ⟨j, done, val⟩ := loop 0#usize xs.val (by simp) present
  simp at val
  have good : j.val < xs.val.length := by
    have lt := List.idxOf_lt_length_iff.mpr present
    simpa [val] using lt
  exact ⟨j, by simp [emitter.index, done, massert, good], val⟩

open Spec.IAP

/-- Only the data used by the generator. No slot numbers appear here. -/
structure ClientData (r : emitter.Client) (c : Client) : Prop where
  registration : decode r.name = c.schema.registration
  group : r.group.map decode = c.group
  fields : r.fields.val.map (decode ∘ input.Claim.name) = c.schema.keys

variable {r : emitter.Client} {c : Client}

theorem member_correct (rep : ClientData r c) (key v : Str) (out : String)
    {x : Policy.Expr} (h : member c (decode key) (decode v) = some x) (p : Option Bool) :
    emitter.member writer out r.fields key v = .ok (out ++ Native.predicate p x) := by
  simp only [member] at h
  split at h
  · rename_i found
    cases h
    have mem := List.idxOf_lt_length_iff.mp found
    rw [← rep.fields] at mem
    obtain ⟨j, done, val⟩ := index_correct input.Claim.Insts.GeneratorEmitterNamed
      input.Claim.name (fun _ => rfl) r.fields key mem
    rw [rep.fields] at val
    simp [emitter.member, done, val, literal_correct, Native.predicate, -String.append_singleton,
      String.append_assoc, show String.singleton ')' = ")" from rfl]
  · contradiction

end GateStudy.EmitterProof
