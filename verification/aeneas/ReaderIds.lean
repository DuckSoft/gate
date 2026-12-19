import IAP.Runtime

open Aeneas Aeneas.Std GateStudy.Contract GateStudy.Spec GateStudy.EmitterProof
namespace GateStudy.ReaderIds

theorem index {offset ps rs} (rows : Rows offset ps rs) (i : Nat) {p : PolicyDecl}
    (atRow : ps[i]? = some p) (native : p.kind ≠ .forward) :
    ∃ id : Usize, id.val = offset + i := by
  induction rows generalizing i with
  | nil => simp at atRow
  | forward n tail ih =>
    cases i with
    | zero => simp at atRow; subst p; contradiction
    | succ j =>
      obtain ⟨id,eq⟩ := ih j (by simpa using atRow)
      exact ⟨id,by omega⟩
  | oidc row id cond tail ih =>
    cases i with
    | zero => exact ⟨row.id,id⟩
    | succ j =>
      obtain ⟨id,eq⟩ := ih j (by simpa using atRow)
      exact ⟨id,by omega⟩

variable {α Config Program : Type} {proj : Config → Input α}
    {env : Environment Config Program} {config : Config} {files : Files} {program : Program}

theorem native (h : RustAccepted proj (build proj env) config files program)
    (k : Index (proj config)) {b : IAP.Binding} (oidc : backend h.nix k = .oidc b) :
    ∃ i c : Usize, i.val = k.val ∧ c.val = provider h.nix k := by
  have ok := h.generated
  cases raw : Marshal.prepare (proj config) with
  | none => cases other : env.other config <;> simp [build,other,raw] at ok
  | some args =>
    let d := proj config
    have shape (kind : PolicyKind) (valid : ValidPolicy d kind)
        (found : (match linkKind h.nix kind valid with
          | none => Backend.forwardAuth
          | some row => Backend.oidc row.binding) = .oidc b) :
        kind ≠ .forward ∧ ((linkKind h.nix kind valid).map Native.Row.provider).getD 0 <
          d.clients.length := by
      cases kind with
      | forward => contradiction
      | oidc key value =>
        refine ⟨by simp,?_⟩
        change d.providers.idxOf key < d.clients.length
        simpa [Input.providers] using List.idxOf_lt_length_iff.mpr valid.1
    have typed : (d.policies.get k).kind ≠ .forward ∧ provider h.nix k < d.clients.length :=
      shape _ (h.nix.backend _ (d.policies.get_mem k)) oidc
    obtain ⟨id,same⟩ := index args.data.inputs k.val
      (List.getElem?_eq_getElem k.isLt) typed.1
    have bound := args.clients.property
    rw [args.data.clients.length_eq] at bound
    have inside := typed.2
    simp only [Usize.max,Usize.numBits] at bound
    exact ⟨id,Usize.ofNatCore (provider h.nix k) (by unfold d at inside; omega),
      by simpa using same,rfl⟩

end GateStudy.ReaderIds
#print axioms GateStudy.ReaderIds.index
#print axioms GateStudy.ReaderIds.native
