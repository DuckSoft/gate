import Emit.ByteText
import Emit.DispatchText
import Tagged.PackedProof

open GateStudy.TDFA GateStudy.Contract.Literal GateStudy.TableText
open GateStudy.DispatchText GateStudy.LexProof
namespace GateStudy.PackedText

def classStart := "static CLASS: [u8; 128] = "
def tableStart := ";\nfn table(path: &[u8], mut i: usize, mut state: usize, r: &mut [usize; "
def loopStart := "]) -> Option<(RouteId, Spans)> {\n    while state < "
def eof := " {\n        let Some(&b) = path.get(i) else {\n            state = cell(state + "
def step := ").0;\n            break;\n        };\n        let (next, op) = cell(state + CLASS[b as usize] as usize);\n        i += 1;\n        match op {\n            0 => {},\n            "
def leave := "\n            _ => unreachable!(),\n        }\n        state = next;\n    }\n    match state - "
def returns := " {\n        "
def done := "\n        _ => unreachable!(),\n    }\n}\n"

structure Parts where
  cells : ByteText.Cells
  classes : List Nat
  bank : Nat
  count : Nat
  width : Nat
  ops : Programs
  exits : List Answer

def source (p : Parts) :=
  ByteText.source p.cells ++ classStart ++ ArrayProof.literal p.classes ++ tableStart ++
  toString p.bank ++ loopStart ++ toString p.count ++ eof ++ toString p.width ++ step ++
  commands p.ops ++ leave ++ toString p.count ++ returns ++ answers 0 p.exits ++ done

def row (a : Answer) : Row := ⟨0,a.1,a.2,#[]⟩

def install (p : Parts) : PackedProof.Table where
  data := p.cells.bytes
  size := p.cells.size
  shift := p.cells.shift
  width := p.width
  count := p.count
  classes := p.classes.map UInt8.ofNat
  programs := fun i => p.ops.lookup i
  results := p.exits.map row

def read : Reader Parts := fun xs => do
  let (cells,rest) ← ByteText.read xs
  let rest ← eat classStart rest
  let (cls,rest) ← ArrayProof.parse 128 rest
  let rest ← eat tableStart rest
  let (bank,rest) ← untilText loopStart rest
  let (count,rest) ← untilText eof rest
  let (width,rest) ← untilText step rest
  let (ops,rest) ← programs rest.length rest
  let rest ← eat leave rest
  let (again,rest) ← untilText returns rest
  let (exits,rest) ← results rest.length 0 rest
  let tail ← eat done rest
  if again = count then some (⟨cells,cls,bank,count,width,ops,exits⟩,tail) else none

private theorem moves (ps : Programs) (tail : List Char) :
    let text := (commands ps).toList ++ (leave.toList ++ tail)
    programs text.length text = some (ps,leave.toList ++ tail) := by
  dsimp only
  have eq : leave.toList = '\n' :: leave.toList.tail := rfl
  rw [eq,List.cons_append]
  apply commands_ok
  rw [List.length_append,List.length_cons]
  exact Nat.lt_add_of_pos_right (by omega)

private theorem finishes (rs : List Answer) (valid : ∀ r ∈ rs, Valid r) (tail : List Char) :
    let text := (answers 0 rs).toList ++ (done.toList ++ tail)
    results text.length 0 text = some (rs,done.toList ++ tail) := by
  dsimp only
  have eq : done.toList = '\n' :: done.toList.tail := rfl
  rw [eq,List.cons_append]
  apply answers_ok _ _ _ valid
  rw [List.length_append,List.length_cons]
  exact Nat.lt_add_of_pos_right (by omega)

set_option maxRecDepth 2048 in
theorem roundtrip (p : Parts) (length : p.classes.length = 128)
    (valid : ∀ r ∈ p.exits, Valid r) (tail : List Char) :
    read ((source p).toList ++ tail) = some (p,tail) := by
  have cls := ArrayProof.parsed p.classes
  rw [length] at cls
  simp only [source,String.toList_append,List.append_assoc,read,Option.bind_eq_bind]
  rw [ByteText.roundtrip,Option.bind_some,eat_ok,Option.bind_some,cls,Option.bind_some]
  rw [eat_ok,Option.bind_some,until_ok loopStart _ _ (by decide),Option.bind_some]
  rw [until_ok eof _ _ (by decide),Option.bind_some,until_ok step _ _ (by rfl),Option.bind_some]
  rw [moves,Option.bind_some,eat_ok,Option.bind_some]
  rw [until_ok returns _ _ (by decide),Option.bind_some,finishes _ valid,Option.bind_some,eat_ok,Option.bind_some]
  simp

end GateStudy.PackedText
#print axioms GateStudy.PackedText.roundtrip
