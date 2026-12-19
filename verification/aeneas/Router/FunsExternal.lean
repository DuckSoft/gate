import Router.Types
open Aeneas Aeneas.Std

namespace GateStudy
/-- The standard Option clone adapter. The address vector is initialized
    with None, so allocation does not clone a payload. -/
def core.option.Option.Insts.CoreCloneClone.clone
    {T : Type} (c : core.clone.Clone T) : Option T → Result (Option T)
  | none => .ok none
  | some x => do let y ← c.clone x; Result.ok (some y)
end GateStudy
