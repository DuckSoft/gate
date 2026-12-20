import Frontend.EmissionProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.EmissionProof GateStudy.AllocationProof
open GateStudy.NumberedProof (Body)

namespace GateStudy.SequenceProof

def chain : List Body → Body
  | [] => .atom .Always
  | x :: xs => .concat x (chain xs)

def choice (x : Body) : List Body → Body
  | [] => x
  | y :: ys => .orElse x (choice y ys)

variable {B T E : Type} {sink : thompson.Builder B T E} {rows : B → Adj}
    {lower : T → Body} {s t : B} {a b : Usize} {items : Slice T}

/-- Data passed to a loop is restricted to the current list of children.
    The recursive contract only concerns those children. -/
structure Children (sink : thompson.Builder B T E) (rows : B → Adj)
    (lower : T → Body) (items : Slice T) : Prop where
  fresh : ∀ {s t c}, sink.SinkInst.fresh s = .ok (.Ok c,t) → Fresh (rows s) c (rows t)
  epsilon : ∀ {s t a b}, sink.SinkInst.epsilon s a b = .ok (.Ok (),t) →
    Insert (rows s) a .Always b (rows t)
  nested : ∀ {s t a b x}, x ∈ items.val → sink.body s x a b = .ok (.Ok (),t) →
    Emit (rows s) a b (lower x) (rows t)

private theorem linear (api : Children sink rows lower items)
    (i : Usize) (xs : List T) (rest : items.val.drop i.val = xs)
    (run : thompson.sequence_loop sink s items a b i = .ok (.Ok (),t)) :
    Emit (rows s) a b (chain (xs.map lower)) (rows t) := by
  induction xs generalizing i a s with
  | nil =>
    have stop : ¬ i < items.len := by simpa using rest
    rw [thompson.sequence_loop.eq_def] at run
    simp [stop] at run
    exact .atom (api.epsilon run)
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,tail⟩ := slice_step rest
    rw [thompson.sequence_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨⟨c|_,u⟩,node,run⟩ := bind_inv run
    all_goals simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨_|_,v⟩,emit,run⟩ := bind_inv run
    all_goals simp at run
    exact .sequence (api.fresh node) (api.nested (List.mem_of_getElem? (read_inv cell)) emit)
      (ih k tail run)

theorem sequence (api : Children sink rows lower items)
    (run : thompson.sequence sink s items a b = .ok (.Ok (),t)) :
    Emit (rows s) a b (chain (items.val.map lower)) (rows t) :=
  linear api 0#usize items.val (by simp) run

private theorem branches (api : Children sink rows lower items)
    (i : Usize) (xs : List T) (rest : items.val.drop i.val = xs)
    (run : thompson.alternatives_loop sink s items a b i = .ok (.Ok (),t)) :
    match xs with
    | [] => s = t
    | x::ys => Emit (rows s) a b (choice (lower x) (ys.map lower)) (rows t) := by
  induction xs generalizing i s with
  | nil =>
    have stop : ¬ i < items.len := by simpa using rest
    rw [thompson.alternatives_loop.eq_def] at run
    simpa [stop] using run
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,tail⟩ := slice_step rest
    rw [thompson.alternatives_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨⟨_|_,u⟩,emit,run⟩ := bind_inv run
    all_goals simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    have first := api.nested (List.mem_of_getElem? (read_inv cell)) emit
    have next := ih k tail run
    cases xs with
    | nil =>
      change u = t at next
      subst u
      exact first
    | cons _ _ => exact .choices first next

theorem alternatives (api : Children sink rows lower items) {x xs}
    (nonempty : items.val = x::xs)
    (run : thompson.alternatives sink s items a b = .ok (.Ok (),t)) :
    Emit (rows s) a b (choice (lower x) (xs.map lower)) (rows t) :=
  branches api 0#usize (x::xs) (by simpa using nonempty) run

#print axioms GateStudy.SequenceProof.sequence
#print axioms GateStudy.SequenceProof.alternatives
end GateStudy.SequenceProof
