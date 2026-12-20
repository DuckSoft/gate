import Emit.TagHead

open GateStudy.Contract.Literal GateStudy.TableText GateStudy.DispatchText
open GateStudy.BranchProof GateStudy.TagHead GateStudy.RenderProof
namespace GateStudy.TagTree

def endLoop (loops : Bool) := if loops then "}\n" else ""
def fallback := "_=>{\n"
def close := "}\n"
def closeCases := "}\n}\n"

def key (fuel : Nat) : Reader (Option (List Nat)) := fun xs => do
  match RangeProof.read fuel xs with
  | none =>
    let tail ← eat fallback xs
    return (none,tail)
  | some (ks,rest) =>
    let tail ← eat beginProgram rest
    return (some ks,tail)

theorem key_ok (ps : List RangeProof.Piece) (well : ∀ p ∈ ps, RangeProof.ends p)
    (ne : ps ≠ []) (fuel : Nat) (room : ps.length ≤ fuel) (tail : List Char) :
    key fuel ((RangeProof.spell ps).toList ++ (beginProgram.toList ++ tail)) =
      some (some (ps.flatMap RangeProof.interval),tail) := by
  have h : RangeProof.read fuel ((RangeProof.spell ps).toList ++ (beginProgram.toList ++ tail)) =
      some (ps.flatMap RangeProof.interval,beginProgram.toList ++ tail) :=
    RangeProof.parse ps well ne fuel room '=' (">{\n".toList ++ tail) (Or.inr rfl)
  simp only [key,h,eat_ok,Option.bind_eq_bind,Option.bind_some,pure]

theorem fallback_ok (fuel : Nat) (tail : List Char) :
    key fuel (fallback.toList ++ tail) = some (none,tail) := by
  have h : RangeProof.read fuel (fallback.toList ++ tail) = none := by
    cases fuel with
    | zero => rfl
    | succ n =>
      have stop : RangeProof.readOne (fallback.toList ++ tail) = none := rfl
      simp [RangeProof.read,stop]
  simp only [key,h,eat_ok,Option.bind_eq_bind,Option.bind_some,pure]

mutual
def readBody : Nat → Reader Body
  | 0, _ => none
  | n+1, xs => do
    let (tok,rest) ← TagHead.read xs
    match tok with
    | .done r => return (.done r,rest)
    | .delegate address => return (.table address,rest)
    | .jump id => return (.jump id,rest)
    | .recur => return (.again,rest)
    | .test loops eof =>
      let (arms,rest) ← readCases n rest
      let tail ← eat (endLoop loops) rest
      return (.test loops eof arms,tail)
def readCases : Nat → Reader Cases
  | 0, _ => none
  | n+1, xs => do
    let (ks,rest) ← key n xs
    let (ws,rest) ← AssignProof.read rest
    let (body,rest) ← readBody n rest
    match ks with
    | none =>
      let tail ← eat closeCases rest
      return (.fallback ws body,tail)
    | some labels =>
      let rest ← eat close rest
      let (arms,tail) ← readCases n rest
      return (.arm labels ws body arms,tail)
end

def emit (ws : MovesProof.Writes) := AssignProof.statement (tuple ws).1 (tuple ws).2

mutual
inductive Printed : Body → String → Prop where
  | done {r} (valid : Valid r) : Printed (.done r) (spelling (.done r))
  | delegate (addr) : Printed (.table addr) (spelling (.delegate addr))
  | jump (id) : Printed (.jump id) (spelling (.jump id))
  | again : Printed .again (spelling .recur)
  | test {loops r arms text} (valid : Valid r) (entries : Entries arms text) :
      Printed (.test loops r arms) (spelling (.test loops r) ++ text ++ endLoop loops)
inductive Entries : Cases → String → Prop where
  | other {body text} (ws) (action : Printed body text) :
      Entries (.fallback ws body) (fallback ++ emit ws ++ text ++ closeCases)
  | arm {body text arms rest} (ps : List RangeProof.Piece)
      (well : ∀ p ∈ ps, RangeProof.ends p) (ne : ps ≠ [])
      (ws) (action : Printed body text) (later : Entries arms rest) :
      Entries (.arm (ps.flatMap RangeProof.interval) ws body arms)
        (RangeProof.spell ps ++ beginProgram ++ emit ws ++ text ++ close ++ rest)
end

variable {body : Body} {text : String}

theorem first (h : Printed body text) (tail : List Char) :
    (text.toList ++ tail).head? ≠ some '(' := by
  cases h with
  | test =>
    simp only [String.toList_append,List.append_assoc]
    exact noParen _ _
  | _ => exact noParen _ _

theorem moves (h : Printed body text) (ws : MovesProof.Writes) (tail : List Char) :
    AssignProof.read ((emit ws).toList ++ (text.toList ++ tail)) =
      some (ws,text.toList ++ tail) :=
  AssignProof.parse ws _ (first h tail)

def Parses {α : Type} (reader : Nat → Reader α) (x : α) (text : String) : Prop :=
  ∀ fuel, text.length ≤ fuel → ∀ tail, reader fuel (text.toList ++ tail) = some (x,tail)

theorem parsed (h : Printed body text) : Parses readBody body text := by
  induction h using Printed.rec
      (motive_2 := fun arms text _ => Parses readCases arms text) with
  | @done r valid =>
    intro fuel bound tail
    have := positive (.done r)
    cases fuel with
    | zero => omega
    | succ => simp only [readBody,TagHead.roundtrip (.done r) valid,Option.bind_eq_bind,Option.bind_some,pure]
  | delegate address =>
    intro fuel bound tail
    have := positive (.delegate address)
    cases fuel with
    | zero => omega
    | succ => simp only [readBody,TagHead.roundtrip (.delegate address) trivial,Option.bind_eq_bind,
        Option.bind_some,pure]
  | jump id =>
    intro fuel bound tail
    have := positive (.jump id)
    cases fuel with
    | zero => omega
    | succ => simp only [readBody,TagHead.roundtrip (.jump id) trivial,Option.bind_eq_bind,
        Option.bind_some,pure]
  | again =>
    intro fuel bound tail
    have := positive .recur
    cases fuel with
    | zero => omega
    | succ => simp only [readBody,TagHead.roundtrip .recur trivial,Option.bind_eq_bind,
        Option.bind_some,pure]
  | @test loops r arms text valid entries ih =>
    intro fuel bound tail
    have := positive (.test loops r)
    simp only [String.length_append] at bound
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [readBody,String.toList_append,List.append_assoc,
        TagHead.roundtrip (.test loops r) valid,Option.bind_eq_bind,Option.bind_some,
        ih n (by omega),eat_ok,pure]
  | other ws action ih =>
    intro fuel bound tail
    simp only [String.length_append,show fallback.length = 5 from rfl] at bound
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [readCases,String.toList_append,List.append_assoc,fallback_ok,moves action,
        Option.bind_eq_bind,Option.bind_some,ih n (by omega),eat_ok,pure]
  | arm ps well ne ws action later ih rest =>
    intro fuel bound tail
    have := NativeProof.pieces ps
    simp only [String.length_append,show beginProgram.length = 4 from rfl] at bound
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [readCases,String.toList_append,List.append_assoc,key_ok ps well ne n (by omega),
        moves action,Option.bind_eq_bind,Option.bind_some,ih n (by omega),eat_ok,rest n (by omega),pure]

end GateStudy.TagTree
#print axioms GateStudy.TagTree.parsed
