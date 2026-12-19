import Walk.Types

open Aeneas Aeneas.Std

namespace walk

/-- Vec::pop is the only external operation used by the extracted loop. -/
def alloc.vec.Vec.pop {T : Type} (_ : Type) (v : alloc.vec.Vec T) :
    Result (Option T × alloc.vec.Vec T) :=
  .ok (v.val.getLast?, .from v.val.dropLast (by
    have h := v.property
    rw [List.length_dropLast]
    omega))

end walk
