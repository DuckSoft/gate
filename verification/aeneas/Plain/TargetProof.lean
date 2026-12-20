import Plain.StateProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.PlainLayoutProof GateStudy.StateProof
namespace GateStudy.TargetProof

abbrev States := Slice state.State
abbrev Words := Slice Usize
abbrev Addresses := Slice (Option Usize)

variable {rows : States} {ids offsets out : Words} {tag width i q : Usize}
  {before after : Addresses}

noncomputable def plan (rows : States) (ids : List Usize) (width : Nat) : Plan where
  table q := decide (q ∈ ids)
  offset q := ids.idxOf q * (width + 1)
  terminal q := ((rows.val[q.val]?).map (fun row => stop row q)).getD false
  winner q := rows.val[q.val]?.bind fun r => r.winner.map UScalar.val

theorem put {T : Type} {a b : Slice T} {v : T}
    (h : a.update q v = .ok b) :
    b.val[q.val]? = some v ∧ ∀ k : Usize, k ≠ q → b.val[k.val]? = a.val[k.val]? := by
  unfold Slice.update at h
  split at h <;> simp at h
  subst b
  rename_i hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  constructor
  · simp [lt]
  · intro k ne
    have diff : q.val ≠ k.val := fun he => ne (UScalar.eq_of_val_eq he.symm)
    simp [diff]

private theorem code {row : state.State} {bit : Bool} {off z : Usize}
    (hit : rows.val[q.val]? = some row)
    (offset : off.val = ids.val.idxOf q * (width.val + 1))
    (checked : state.terminal row q = .ok bit)
    (h : (if bit then (do let x ← state.encode row; tag + x) else Result.ok off) = Result.ok z) :
    z.val = cell (plan rows ids.val width.val) tag.val q := by
  cases bit
  · simp at h
    subst z
    simp [cell,plan,hit,stop,checked,offset]
  · simp only [↓reduceIte] at h
    obtain ⟨v,enc,plus⟩ := bind_inv h
    simp [cell,plan,hit,stop,checked,add plus,word enc]

structure Filled (rows : States) (ids : Words) (width tag : Usize)
    (offsets out : Words) (before after : Addresses) (xs : List Usize) : Prop where
  present : ∀ q ∈ xs, ∃ row off value, rows.val[q.val]? = some row ∧
    out.val[q.val]? = some off ∧ off.val = ids.val.idxOf q * (width.val + 1) ∧
    after.val[q.val]? = some (some value) ∧
    value.val = cell (plan rows ids.val width.val) tag.val q
  absent : ∀ q : Usize, q ∉ xs →
    out.val[q.val]? = offsets.val[q.val]? ∧ after.val[q.val]? = before.val[q.val]?

private theorem loop (unique : ids.val.Nodup) (xs : List Usize) (tail : ids.val.drop i.val = xs)
    (run : state.targets_loop rows ids width tag offsets before i = .ok (out,after)) :
    Filled rows ids width tag offsets out before after xs := by
  induction xs generalizing i offsets before with
  | nil =>
    have done : ¬ i < ids.len := by simpa using tail
    rw [state.targets_loop.eq_def] at run
    simp [done] at run
    obtain ⟨rfl,rfl⟩ := run
    constructor <;> simp
  | cons x xs ih =>
    obtain ⟨lt,at_i,j,inc,rest⟩ := slice_step tail
    have fresh : x ∉ xs := (List.nodup_cons.mp (by rw [← tail]; exact unique.drop : (x::xs).Nodup)).1
    have index : ids.val.idxOf x = i.val := by
      have pos := List.getElem?_eq_some_iff.mp (read_inv at_i)
      obtain ⟨bound,eq⟩ := pos
      rw [← eq,unique.idxOf_getElem]
    rw [state.targets_loop.eq_def] at run
    simp only [ite_eq_left lt,at_i,bind_ok,inc] at run
    obtain ⟨row,getRow,run⟩ := bind_inv run
    obtain ⟨stride,plus,run⟩ := bind_inv run
    obtain ⟨off,times,run⟩ := bind_inv run
    obtain ⟨os,writeOff,run⟩ := bind_inv run
    obtain ⟨bit,check,run⟩ := bind_inv run
    obtain ⟨z,addr,run⟩ := bind_inv run
    obtain ⟨addrs,writeAddr,run⟩ := bind_inv run
    have offEq : off.val = ids.val.idxOf x * (width.val + 1) := by
      rw [index,mul times,next_inv plus]
    have addrEq := code (read_inv getRow) offEq check addr
    have suffix := ih rest run
    obtain ⟨op,ou⟩ := put writeOff
    obtain ⟨ap,au⟩ := put writeAddr
    constructor
    · intro q h
      rcases List.mem_cons.mp h with rfl|mem
      · obtain ⟨offKeep,addrKeep⟩ := suffix.absent _ fresh
        exact ⟨row,off,z,read_inv getRow,offKeep.trans op,offEq,addrKeep.trans ap,addrEq⟩
      · exact suffix.present q mem
    · intro q h
      simp only [List.mem_cons,not_or] at h
      obtain ⟨ok,ak⟩ := suffix.absent q h.2
      exact ⟨ok.trans (ou q h.1),ak.trans (au q h.1)⟩

theorem targets (unique : ids.val.Nodup)
    (run : state.targets rows ids width tag offsets before = .ok (out,after)) :
    Filled rows ids width tag offsets out before after ids.val :=
  loop unique ids.val (i := 0#usize) (by simp) run

end GateStudy.TargetProof
#print axioms GateStudy.TargetProof.targets
