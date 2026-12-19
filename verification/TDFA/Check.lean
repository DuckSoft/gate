import Lean.Data.Json
import TDFA.Certificate

/- File I/O and decoding are deliberately outside the proof modules. -/
open Lean (Json toJson)
open GateStudy.TDFA

abbrev Parse := Except String

def list (j : Json) (read : Json → Parse α) : Parse (List α) := do
  (← j.getArr?).toList.mapM read

def items (j : Json) : Parse (List Json) := list j pure

def index (j : Json) : Parse (Option Nat) := do
  if (← j.getInt?) = -1 then return none
  return some (← j.getNat?)

def source (j : Json) : Parse Source := do
  if (← j.getInt?) = -2 then return .boundary
  return cell (← index j)

def parseEdge (j : Json) : Parse Edge := do
  let [target, moves] ← items j | throw "expected [target, moves]"
  return ⟨← target.getNat?, ← list moves source⟩

def parseRow (j : Json) : Parse Row := do
  let [count, winner, values, edges] ← items j | throw "bad state"
  return ⟨← count.getNat?, ← index winner, ← list values source, ← (← edges.getArr?).mapM parseEdge⟩

def parseFrame (j : Json) : Parse Frame := do
  let [left, right, eqs, next] ← items j | throw "bad frame"
  let equations ← list eqs fun eq => do
    let [x, y] ← items eq | throw "bad equation"
    return (← index x, ← index y)
  return ⟨← left.getNat?, ← right.getNat?, equations, ← (← next.getArr?).mapM Json.getNat?⟩

structure Bundle where
  groups : Array Nat
  raw : Machine
  candidate : Machine
  proof : Certificate

def parseBundle (j : Json) : Parse Bundle := do
  let [.str "gate-tdfa", version, groups, raw, candidate, frames] ← items j | throw "bad bundle"
  unless version == toJson 1 do throw "unsupported format"
  let arities ← (← groups.getArr?).mapM Json.getNat?
  let g ← (← raw.getArr?).mapM parseRow
  let h ← (← candidate.getArr?).mapM parseRow
  let c ← (← frames.getArr?).mapM parseFrame
  return ⟨arities, g, h, c⟩

def main (args : List String) : IO Unit := do
  let mode :: files := args | throw (IO.userError "expected mode and files")
  unless (mode == "accept" || mode == "reject") && !files.isEmpty do
    throw (IO.userError "expected accept|reject and at least one certificate")
  for file in files do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let ⟨groups, g, h, c⟩ ← IO.ofExcept (parseBundle json)
    let ok := accepts groups g h c
    unless ok == (mode == "accept") do
      throw (IO.userError s!"{file} unexpected result {ok}")
    IO.println s!"{mode} {file} ({c.size} frames)"
