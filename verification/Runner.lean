import Policy

/- Differential check against the actual Rust loop, independent of the
   source compiler. Both terminals and every legal successor are considered
   at every instruction. Slot i reads bit i in each possible valuation. -/
open GateStudy.Policy

def tapes (pc : Nat) : Nat → List Code
  | 0 => [[]]
  | n+1 =>
    let edges := [Jump.stop false, .stop true] ++ (List.range n).map Jump.skip
    let tails := tapes (pc+1) n
    edges.flatMap fun yes => edges.flatMap fun no =>
      tails.map fun tail => ⟨.member pc "x", yes, no⟩ :: tail

def main : IO Unit := do
  let mut answers := ""
  for size in [1:5] do
    for code in tapes 0 size do
      for bits in [0:2^size] do
        let s : Snapshot := ⟨"", fun i => if bits.testBit i then ["x"] else []⟩
        let some answer := run s code (.skip 0) | throw (IO.userError "invalid jump")
        answers := answers.push (if answer then '1' else '0')
  IO.println answers
