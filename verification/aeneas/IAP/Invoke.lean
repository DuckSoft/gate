import IAP.Arguments

open Aeneas Aeneas.Std GateStudy.ReaderProof GateStudy.EmitterProof GateStudy.Contract
open GateStudy.Policy (Atom)
namespace GateStudy.Invoke

/-- Recover Rust arguments from a parsed token. Oversized literals and
    indices fail instead of silently truncating to a machine word. -/
def arguments : Atom → Result Call
  | .subject value => do
    let v ← alloc.string.String.as_str value
    Result.ok (.subject v)
  | .member i value => do
    let slot ← UScalar.tryMk .Usize i
    let v ← alloc.string.String.as_str value
    Result.ok (.contains slot v)

private theorem string (v : Str) :
    ∃ w, alloc.string.String.as_str (decode v) = .ok w ∧ decode w = decode v := by
  have bound : (decode v).toByteArray.size ≤ Usize.max := by
    simp only [decode,String.fromUTF8?]
    split
    · change (v.val.map (fun x => UInt8.ofNat x.val)).toByteArray.size ≤ Usize.max
      rw [List.size_toByteArray,List.length_map]
      exact v.property
    · exact Nat.zero_le _
  have ok : ∃ w, alloc.string.String.as_str (decode v) = .ok w := by
    simp only [alloc.string.String.as_str]
    split
    · exact ⟨_,rfl⟩
    · simp only [List.length_map,bytes_list,Array.length_toList] at *
      contradiction
  obtain ⟨w,h⟩ := ok
  exact ⟨w,h,PlanProof.borrowed h⟩

theorem recover {a : Atom} (valid : Arguments.valid a) :
    ∃ call, arguments a = .ok call ∧ atom call = a := by
  obtain ⟨raw,rfl⟩ := valid
  cases raw with
  | subject v =>
    obtain ⟨w,ok,eq⟩ := string v
    exact ⟨.subject w,by simp [arguments,atom,ok],by simp [atom,eq]⟩
  | contains i v =>
    obtain ⟨w,ok,eq⟩ := string v
    have good : UScalar.tryMk .Usize i.val = .ok i := by
      unfold UScalar.tryMk UScalar.tryMkOpt
      split
      · simp; exact UScalar.eq_of_val_eq rfl
      · rename_i h; apply False.elim; apply h
        simp [UScalar.check_bounds,UScalarTy.numBits]; exact i.bv.isLt
    exact ⟨.contains i w,by simp [arguments,atom,ok,good],by simp [atom,eq]⟩

theorem read {a : Atom} (s : reader.Snapshot) (valid : Arguments.valid a) :
    ∃ c, arguments a = .ok c ∧ atom c = a ∧
      invoke s c = .ok (Policy.read (project s) a) := by
  obtain ⟨c,ok,rfl⟩ := recover valid
  refine ⟨c,ok,rfl,?_⟩
  cases c <;> simp only [invoke,atom,subject,contains]

end GateStudy.Invoke
#print axioms GateStudy.Invoke.recover
#print axioms GateStudy.Invoke.read
