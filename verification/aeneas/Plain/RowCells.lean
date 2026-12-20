import Plain.TargetProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.PlainLayoutProof GateStudy.PlainArrayProof
open GateStudy.TargetProof GateStudy.WalkVec
namespace GateStudy.RowCells

variable {rows : States} {ids offsets os cols : Words} {tag width i q : Usize}
  {before after : Addresses} {out result : Vec Usize}

structure AddressesReady (rows : States) (ids : Words) (width tag : Usize) (after : Addresses) :
    Prop where
  row : ∀ q ∈ ids.val, ∃ row, rows.val[q.val]? = some row
  packed : ∀ (q addr : Usize), after.val[q.val]? = some (some addr) →
    q ∈ ids.val ∧ addr.val = cell (plan rows ids.val width.val) tag.val q

theorem ready (init : ∀ x ∈ before.val, x = none)
    (filled : Filled rows ids width tag offsets os before after ids.val) :
    AddressesReady rows ids width tag after where
  row q mem := by
    obtain ⟨row,_,_,read,_⟩ := filled.present q mem
    exact ⟨row,read⟩
  packed q addr got := by
    by_cases h : q ∈ ids.val
    · obtain ⟨_,_,z,_,_,_,hit,eq⟩ := filled.present q h
      rw [got] at hit
      have same : addr = z := by simpa using hit
      exact ⟨h,same.symm ▸ eq⟩
    · rw [(filled.absent q h).2] at got
      have := init _ (List.mem_of_getElem? got)
      contradiction

def byte (b : Usize) := UInt8.ofNat b.val
def dest (rows : States) : Edge := fun q b =>
  ((rows.val[q.val]?).bind (fun r => r.next.val[b.toNat]?)).getD 0#usize

def values (out : Vec Usize) := out.val.map UScalar.val

private theorem inner {row final : state.State}
    (h : AddressesReady rows ids width tag after)
    (at_q : rows.val[q.val]? = some row) (xs : List Usize) (rest : cols.val.drop i.val = xs)
    (bound : ∀ x ∈ xs, x.val < 128)
    (run : state.cells_loop0_loop0 cols after out row i = .ok (result,final)) :
    final = row ∧ (∀ b ∈ xs.map byte, dest rows q b ∈ ids.val) ∧
      values result = values out ++
        (xs.map byte).map (fun b => cell (plan rows ids.val width.val) tag.val (dest rows q b)) := by
  induction xs generalizing i out with
  | nil =>
    have done : ¬ i < cols.len := by simpa using rest
    rw [state.cells_loop0_loop0.eq_def] at run
    simp [done] at run
    obtain ⟨rfl,rfl⟩ := run
    simp
  | cons b xs ih =>
    obtain ⟨lt,at_i,j,inc,tail⟩ := slice_step rest
    obtain ⟨small,more⟩ := List.forall_mem_cons.mp bound
    rw [state.cells_loop0_loop0.eq_def] at run
    simp only [ite_eq_left lt,at_i,bind_ok,inc] at run
    obtain ⟨t,read,run⟩ := bind_inv run
    obtain ⟨a,get,run⟩ := bind_inv run
    obtain ⟨z,someAddr,run⟩ := bind_inv run
    have someZ : a = some z := by
      cases a <;> simp [core.option.Option.unwrap] at someAddr ⊢; exact someAddr
    obtain ⟨mid,write,run⟩ := bind_inv run
    obtain ⟨eq,closed,finish⟩ := ih tail more run
    obtain ⟨mem,v⟩ := h.packed t z ((read_inv get).trans (congrArg some someZ))
    have bval : (byte b).toNat = b.val := by
      simp [byte,Nat.mod_eq_of_lt (show b.val < 256 by omega)]
    have link : dest rows q (byte b) = t := by
      simp [dest,at_q,bval,StateProof.read read]
    refine ⟨eq,by rw [List.map_cons]; exact List.forall_mem_cons.mpr ⟨by rw [link]; exact mem,closed⟩,?_⟩
    rw [finish]
    simp [values,push write,v,link]

private theorem outer (h : AddressesReady rows ids width tag after)
    (xs : List Usize) (rest : ids.val.drop i.val = xs)
    (bound : ∀ x ∈ cols.val, x.val < 128)
    (run : state.cells_loop0 rows ids cols after out i = .ok result) :
    (∀ q ∈ xs, ∀ b ∈ cols.val.map byte, dest rows q b ∈ ids.val) ∧
    values result = values out ++
      flatten xs (plan rows ids.val width.val) (dest rows) (cols.val.map byte) tag.val := by
  induction xs generalizing i out with
  | nil =>
    have done : ¬ i < ids.len := by simpa using rest
    rw [state.cells_loop0.eq_def] at run
    simp [done] at run
    subst out; simp [flatten]
  | cons q xs ih =>
    obtain ⟨lt,at_i,j,inc,tail⟩ := slice_step rest
    rw [state.cells_loop0.eq_def] at run
    simp only [ite_eq_left lt,at_i,bind_ok,inc] at run
    obtain ⟨row,get,run⟩ := bind_inv run
    obtain ⟨⟨mid,final⟩,writeRow,run⟩ := bind_inv run
    obtain ⟨eq,closed,line⟩ := inner h (read_inv get) cols.val (by simp) bound writeRow
    subst final
    obtain ⟨z,last,run⟩ := bind_inv run
    obtain ⟨added,write,run⟩ := bind_inv run
    obtain ⟨keep,finish⟩ := ih tail run
    refine ⟨List.forall_mem_cons.mpr ⟨closed,keep⟩,?_⟩
    have plus : values added = values mid ++ [z.val] := by simp [values,push write]
    rw [finish,plus,line]
    simp [flatten,payload,plan,read_inv get,StateProof.word last]

theorem cells (h : AddressesReady rows ids width tag after)
    (bound : ∀ x ∈ cols.val, x.val < 128)
    (empty : out.val = [])
    (run : state.cells rows ids cols after out = .ok result) :
    (∀ q ∈ ids.val, ∀ b ∈ cols.val.map byte, dest rows q b ∈ ids.val) ∧
    values result =
      flatten ids.val (plan rows ids.val width.val) (dest rows) (cols.val.map byte) tag.val := by
  simpa only [show values out = [] by simp [values,empty],List.nil_append] using
    outer h ids.val (i := 0#usize) (by simp) bound run

end GateStudy.RowCells
#print axioms GateStudy.RowCells.cells
