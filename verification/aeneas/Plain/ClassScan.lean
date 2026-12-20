import Plain.ColumnProof
open Aeneas Aeneas.Std GateStudy.Loops GateStudy.PlainArrayProof
open GateStudy.TargetProof GateStudy.RowCells GateStudy.WalkVec GateStudy.ColumnsProof
open GateStudy.ColumnProof
namespace GateStudy.ClassScan

abbrev Class := Slice U8
variable {rows : States} {ids : Words} {d : Map} {reps result : Vec Usize}
    {s out : Class} {b : Usize}

def value (x : U8) := UInt8.ofNat x.val

private theorem set {x : U8} (h : s.update b x = .ok out) :
    out.val.length = s.val.length ∧ out.val[b.val]? = some x ∧
      ∀ k : Nat, k ≠ b.val → out.val[k]? = s.val[k]? := by
  unfold Slice.update at h
  split at h <;> simp at h
  subst out
  rename_i hit
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  refine ⟨by simp,by simp [lt],?_⟩
  intro k ne; simp [Ne.symm ne]

def suffix (n : Nat) := (List.range' n (128-n)).map UInt8.ofNat

structure Output (f : UInt8 → Key) (s out : Class) (reps result : Vec Usize) (n : Nat) : Prop where
  size : out.val.length = s.val.length
  earlier : ∀ k : Nat, k < n ∨ 128 ≤ k → out.val[k]? = s.val[k]?
  bounded : ∀ b ∈ result.val, b.val < 128
  cols : result.val.map byte =
    (suffix n).foldl (GateStudy.ColumnsProof.insert f) (reps.val.map byte)
  slot : ∀ k : Nat, n ≤ k → k < 128 → (out.val.map value)[k]? =
    some (UInt8.ofNat (((result.val.map byte).map f).idxOf (f (UInt8.ofNat k))))

private theorem narrow (x : Usize) : value (UScalar.cast .U8 x) = UInt8.ofNat x.val := by
  apply UInt8.toNat_inj.mp
  simp [value,UScalar.cast_val_eq,UScalarTy.numBits]

theorem scan {s : Class} {b : Usize} {reps : Vec Usize} {d : Map}
    (valid : Valid d ((reps.val.map byte).map (keyOf rows ids)))
    (bound : ∀ x ∈ reps.val, x.val < 128)
    (run : state.columns_loop intern rows ids s reps d b = .ok (out,result)) :
    Output (keyOf rows ids) s out reps result b.val := by
  rw [state.columns_loop.eq_def] at run
  split at run
  · rename_i lt
    have small : b.val < 128 := by simpa [state.ALPHABET] using lt
    obtain ⟨key,get,run⟩ := bind_inv run
    have keyEq : key.val = keyOf rows ids (byte b) := column small get
    let i := (d key.val).getD (alloc.vec.Vec.len reps)
    have slot : i.val = ((reps.val.map byte).map (keyOf rows ids)).idxOf (keyOf rows ids (byte b)) := by
      rw [← keyEq]
      exact lookup valid _ (by simp [alloc.vec.Vec.val])
    simp only [intern,bind_ok,lift] at run
    obtain ⟨next,choose,run⟩ := bind_inv run
    obtain ⟨classes,put,run⟩ := bind_inv run
    obtain ⟨j,inc,run⟩ := bind_inv run
    have jump := next_inv inc
    obtain ⟨cols,new,subset⟩ := step _ _ valid slot (b := b) rfl choose
    rw [← keyEq] at new
    have bounded : ∀ x ∈ next.val, x.val < 128 := by
      intro x h
      rcases subset x h with rfl|old
      · exact small
      · exact bound x old
    have later := scan new bounded run
    obtain ⟨length,written,other⟩ := set put
    have rest : suffix b.val = byte b :: suffix j.val := by
      unfold suffix
      rw [show 128-b.val = (128-j.val)+1 by omega,List.range'_succ,jump]
      rfl
    refine ⟨later.size.trans length,?_,later.bounded,?_,?_⟩
    · intro k outside
      exact (later.earlier k (by omega)).trans (other k (by omega))
    · rw [rest,List.foldl_cons,later.cols,cols]
    · intro k lo hi
      by_cases eq : k = b.val
      · subst k
        rw [List.getElem?_map,later.earlier _ (by omega),written,later.cols,cols,
          show UInt8.ofNat b.val = byte b from rfl,stable,← slot]
        exact congrArg some (narrow i)
      · exact later.slot k (by omega) hi
  · rename_i no
    have le : 128 ≤ b.val := by simpa [state.ALPHABET] using no
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨rfl,fun _ _ => rfl,bound,by simp [suffix,Nat.sub_eq_zero_of_le le],
      fun _ _ _ => by omega⟩
termination_by 128 - b.val
decreasing_by omega


theorem columns (len : s.val.length = 256) (zero : ∀ x ∈ s.val, x.val = 0)
    (empty : reps.val = [])
    (run : state.columns intern rows ids s reps (fun _ => none) = .ok (out,result)) :
    out.val.length = 256 ∧ (∀ b ∈ result.val, b.val < 128) ∧
    result.val.map byte = representatives (keyOf rows ids) ∧
    out.val.map value = classes ids.val (dest rows) (result.val.map byte) := by
  have c := scan (rows := rows) (ids := ids) (reps := reps) (b := 0#usize)
    (d := fun _ => none) (by simp [Valid,empty]) (by simp [empty]) run
  have size := c.size.trans len
  refine ⟨size,c.bounded,?_,?_⟩
  · rw [c.cols,empty];rfl
  · apply List.ext_getElem
    · simp [size,classes]
    intro k hk _
    have lt : k < 256 := by simpa [size] using hk
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hk]
    by_cases small : k < 128
    · rw [c.slot k (by simp) small]
      simp [classes,small,index,keyOf]
    · have before := c.earlier k (Or.inr (Nat.le_of_not_lt small))
      have pos : k < s.val.length := by omega
      rw [List.getElem?_map,before,List.getElem?_eq_getElem pos]
      simp [classes,small,value,zero _ (List.getElem_mem pos)]

end GateStudy.ClassScan
#print axioms GateStudy.ClassScan.columns
