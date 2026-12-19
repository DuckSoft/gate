import Check
import Lean

/- Reflect one actual certificate into closed Lean data. The kernel checks
   acceptance by reduction, independently of the CLI evaluation result. -/
namespace GateStudy.TDFA.Example
open Lean GateStudy.Spec.Path

deriving instance ToExpr for Source
deriving instance ToExpr for Edge
deriving instance ToExpr for Row
deriving instance ToExpr for Frame
deriving instance ToExpr for Bundle

elab "readBundle " file:str : term => do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file.getString))
  return toExpr (← IO.ofExcept (parseBundle j))

def bundle : Bundle := readBundle "valid/quotient-native.json"

set_option maxHeartbeats 2000000 in
theorem accepted : accepts bundle.groups bundle.raw bundle.candidate bundle.proof := by
  decide +kernel

theorem preserves (p : Bytes) (h : p.all graphic) :
    run bundle.raw p = run bundle.candidate p :=
  sound accepted p h

#print axioms preserves

end GateStudy.TDFA.Example
