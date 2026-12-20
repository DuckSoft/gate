import Reader.Types
import Shared.Writer

open Aeneas Aeneas.Std GateStudy.EmitterProof

namespace reader

/-- The three standard-library operations left external by Charon.
    String equality uses the same UTF-8 interpretation as the emitter. -/
def Str.Insts.CoreCmpPartialEqStr.eq (a b : Str) : Result Bool :=
  .ok (decode a == decode b)

def alloc.string.String.Insts.CoreCmpPartialEqStr.eq (a : String) (b : Str) : Result Bool :=
  .ok (a == decode b)

def scan {T F : Type} (f : core.ops.function.FnMut F T Bool)
    (s : Slice T) (i : Nat) (c : F) :
    List T → Result (Bool × core.slice.iter.Iter T)
  | [] => .ok (false, ⟨s,i⟩)
  | x :: xs => do
    let (hit,next) ← f.call_mut c x
    if hit then .ok (true, ⟨s,i+1⟩) else
      scan f s (i+1) next xs

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
    {T F : Type} (f : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.Iter T) (c : F) :=
  scan f it.slice it.i c (it.slice.val.drop it.i)

end reader
