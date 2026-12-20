import Reader.Funs

open Aeneas Aeneas.Std reader GateStudy.EmitterProof
namespace GateStudy.ReaderProof

def project (snap : reader.Snapshot) : Policy.Snapshot where
  subject := decode snap.subject
  values i := (snap.slots.val[i]?.map (·.val)).getD []

theorem subject (s : reader.Snapshot) (v : Str) :
    reader.Snapshot.Insts.ReaderClaims.subject s v =
      .ok (Policy.read (project s) (.subject (decode v))) := by rfl

private abbrev cmp :=
  ClaimsSnapshot.contains.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared6StringBool

private theorem any (s : Slice String) (v : Str) (i : Nat) (xs : List String) :
    ∃ it, scan cmp s i v xs = .ok (xs.contains (decode v),it) := by
  induction xs generalizing i with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    rw [scan]
    simp [cmp,
      ClaimsSnapshot.contains.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared6StringBool.call_mut,
      reader.alloc.string.String.Insts.CoreCmpPartialEqStr.eq]
    by_cases hit : x = decode v
    · subst x; simp
    · simpa [hit, Ne.symm hit] using ih (i+1)

theorem contains (s : reader.Snapshot) (i : Usize) (v : Str) :
    reader.Snapshot.Insts.ReaderClaims.contains s i v =
      .ok (Policy.read (project s) (.member i.val (decode v))) := by
  simp only [reader.Snapshot.Insts.ReaderClaims.contains,core.slice.Slice.get,
    core.slice.index.Usize.get,Policy.read,project]
  simp
  cases h : s.slots.val[i.val]? with
  | none => rfl
  | some row =>
    obtain ⟨it,stop⟩ := any (alloc.vec.Vec.deref row) v 0 (alloc.vec.Vec.deref row).val
    simp [core.option.Option.is_some_and,
      ClaimsSnapshot.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared3VecStringBool.call_once,
      core.slice.Slice.iter,reader.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any]
    rw [stop]
    simp [alloc.vec.Vec.deref]

/-- Rust arguments at the two method boundaries. The slot is a usize,
    so this representation does not silently truncate large indices. -/
inductive Call where
  | subject (value : Str)
  | contains (slot : Usize) (value : Str)

def atom : Call → Policy.Atom
  | .subject v => .subject (decode v)
  | .contains i v => .member i.val (decode v)

def invoke (s : reader.Snapshot) : Call → Result Bool
  | .subject v => reader.Snapshot.Insts.ReaderClaims.subject s v
  | .contains i v => reader.Snapshot.Insts.ReaderClaims.contains s i v

theorem invoke_all (s : reader.Snapshot) (calls : List Call) :
    calls.mapM (invoke s) = .ok ((calls.map atom).map (Policy.read (project s))) := by
  induction calls with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,ih]
    cases a <;> simp [invoke,atom,subject,contains] <;>
      rw [← bind_pure_comp,bind_tc_ok] <;> rfl

#print axioms invoke_all
#print axioms subject
#print axioms contains
end GateStudy.ReaderProof
