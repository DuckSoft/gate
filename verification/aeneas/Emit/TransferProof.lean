import Emit.PrepareProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.PlainEmitProof GateStudy.PlainLayoutProof
open GateStudy.PrepareProof GateStudy.BindProof GateStudy.selectors.native GateStudy.ModuleProof
namespace GateStudy.TransferProof

variable {rows : TargetProof.States} {flags shared : Slice Bool} {os : WalkVec.Vec Usize}
    {s before after : String} {target depth : Usize} {c : Continuation}

/-- Inline emits no bytes itself. Only this case asks the caller
    to write a nested block. A scheduled jump records its own target. -/
inductive Step (p : Prepared rows flags os s) (blocks : Blocks) (target : Usize)
    (before : String) : Continuation → String → Prop where
  | done {after : String} {body}
      (action : Transfer (p.program blocks) p.table (jump p.layout target) before body after []) :
      Step p blocks target before .Done after
  | schedule {after : String}
      (action : Transfer (p.program blocks) p.table (jump p.layout target)
        before (.jump target.val) after [target.val]) :
      Step p blocks target before .Schedule after
  | inline (next : jump p.layout target = .block target.val) :
      Step p blocks target before .Inline before

theorem transition_correct (p : Prepared rows flags os s) (blocks : Blocks)
    (run : transition buffer before rows flags os.slice shared target depth = .ok (c,after)) :
    Step p blocks target before c after := by
  unfold transition at run
  obtain ⟨bit,test,run⟩ := bind_inv run
  have flag := read_inv test
  cases bit with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨off,read,run⟩ := bind_inv run
    obtain ⟨text,printed,run⟩ := bind_inv run
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨eq,t,found,same⟩ := handoff p blocks target flag off (read_inv read)
    apply Step.done (body := .table off.val)
    rw [eq]
    exact .delegate found same printed
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨row,read,run⟩ := bind_inv run
    obtain ⟨stop,checked,run⟩ := bind_inv run
    have no : target ∉ p.ids := by rw [p.selected,flag]; simp
    have next : jump p.layout target =
        if stop then .done (row.winner.map UScalar.val) else .block target.val := by
      simp [jump,Prepared.layout,TargetProof.plan,no,read_inv read,StateProof.stop,checked]
    cases stop with
    | true =>
      simp only [↓reduceIte] at run next
      obtain ⟨text,printed,run⟩ := bind_inv run
      simp at run
      obtain ⟨rfl,rfl⟩ := run
      apply Step.done (body := .done (row.winner.map UScalar.val))
      rw [next]
      exact .done printed
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at run next
      obtain ⟨common,_,run⟩ := bind_inv run
      split at run
      · obtain ⟨text,printed,run⟩ := bind_inv run
        simp at run
        obtain ⟨rfl,rfl⟩ := run
        apply Step.schedule
        rw [next]
        exact .jump printed
      split at run
      · obtain ⟨text,printed,run⟩ := bind_inv run
        simp at run
        obtain ⟨rfl,rfl⟩ := run
        apply Step.schedule
        rw [next]
        exact .jump printed
      · simp at run
        obtain ⟨rfl,rfl⟩ := run
        exact .inline next

end GateStudy.TransferProof
#print axioms GateStudy.TransferProof.transition_correct
