import Shared.ArrayProof
import Plain.PlainArrayProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.ModuleProof GateStudy.EmitterProof
open GateStudy.Contract.Literal GateStudy.ArrayProof
namespace GateStudy.TableText

def start := "fn table(path: &[u8], mut row: usize) -> Option<RouteId> {\n        static CLASS: [u8; 256] = "
def data := ";\n        static DATA: ["
def walk := ";\n        for &byte in path {\n            row = DATA[row + CLASS[byte as usize] as usize] as usize;\n            if row >= "
def terminal := " {\n                return ((row - "
def result := ") as u32).checked_sub(1).map(RouteId);\n            }\n        }\n        (DATA[row + "
def finish := "] as u32).checked_sub(1).map(RouteId)\n    }\n"

structure Table where
  classes : List Nat
  cells : List Nat
  width : Nat
  tag : Nat

def source (t : Table) :=
  start ++ literal t.classes ++ data ++ (if t.tag = 32768 then "u16" else "u32") ++
  "; " ++ toString t.cells.length ++ "] = " ++ literal t.cells ++ walk ++
  toString t.tag ++ terminal ++ toString t.tag ++ result ++ toString t.width ++ finish

def view (keys : Slice U8) (cells : Slice Usize) (width tag : Usize) : Table :=
  ⟨keys.val.map UScalar.val,cells.val.map UScalar.val,width.val,tag.val⟩

private theorem bytes (s : Slice U8) (out : String) :
    selectors.array core.marker.CopyU8 (core.convert.IntoFrom core.convert.FromUsizeU8)
      buffer out s = .ok (out ++ literal (s.val.map UScalar.val)) := by
  simpa [core.convert.num.FromUsizeU8.from_val_eq] using printed
    (core.convert.IntoFrom core.convert.FromUsizeU8) core.convert.num.FromUsizeU8.from
    core.marker.CopyU8 (fun _ => rfl) s out

private theorem words (s : Slice Usize) (out : String) :
    selectors.array core.marker.CopyUsize (core.convert.IntoFrom (core.convert.FromSame Usize))
      buffer out s = .ok (out ++ literal (s.val.map UScalar.val)) :=
  printed _ id _ (fun _ => rfl) s out

theorem emitted (keys : Slice U8) (cells : Slice Usize) (width tag : Usize) (out : String) :
    selectors.plain_table buffer out keys cells width tag =
      .ok (out ++ source (view keys cells width tag)) := by
  have txt (s : String) (x : Str) : buffer.text s x = .ok (s ++ decode x) := rfl
  have dec (s : String) (x : Usize) : buffer.decimal s x = .ok (s ++ toString x.val) := rfl
  have eq : tag = 32768#usize ↔ tag.val = 32768 := ⟨by intro h; simp [h],
    fun h => UScalar.eq_of_val_eq (by simp [h])⟩
  by_cases h : tag = 32768#usize <;>
    simp only [selectors.plain_table,txt,dec,bytes,words,bind_ok,decode_toStr,eq,
      source,view,start,data,walk,terminal,result,finish,List.length_map,String.append_assoc] <;>
    simp [← eq,h]

def eat (s : String) (xs : List Char) : Option (List Char) :=
  if xs.take s.toList.length = s.toList then some (xs.drop s.toList.length) else none

theorem eat_ok (s : String) (xs : List Char) :
    eat s (s.toList ++ xs) = some xs := by simp [eat]

def kind : Reader Bool
  | 'u' :: '1' :: '6' :: xs => some (true,xs)
  | 'u' :: '3' :: '2' :: xs => some (false,xs)
  | _ => none

def reader : Reader Table := fun input => do
  let s ← eat start input
  let (keys,s) ← parse 256 s
  let s ← eat data s
  let (small,s) ← kind s
  let s ← eat "; " s
  let (n,s) ← number 10 s
  let s ← eat "] = " s
  let (values,s) ← parse n s
  let s ← eat walk s
  let (tag,s) ← number 10 s
  let s ← eat terminal s
  let (again,s) ← number 10 s
  let s ← eat result s
  let (width,s) ← number 10 s
  let rest ← eat finish s
  if tag = again ∧ small = decide (tag = 32768) then
    some (⟨keys,values,width,tag⟩,rest)
  else none

private theorem read_num (n : Nat) (endText : String) (tail : List Char)
    (ok : (endText.toList.head?.map (digit 10)) = some false) :
    number 10 ((toString n).toList ++ (endText.toList ++ tail)) =
      some (n,endText.toList ++ tail) := by
  cases h : endText.toList with
  | nil => simp [h] at ok
  | cons c cs =>
    simp [h] at ok
    exact decimal n c (cs ++ tail) ok

private theorem type_ok (n : Nat) (xs : List Char) :
    kind ((if n = 32768 then "u16" else "u32").toList ++ xs) =
      some (decide (n = 32768),xs) := by
  by_cases h : n = 32768 <;> simp only [h,↓reduceIte,decide_true,decide_false] <;> rfl

theorem parsed_source (t : Table) (size : t.classes.length = 256) (tail : List Char) :
    reader ((source t).toList ++ tail) = some (t,tail) := by
  have cls := parsed t.classes
  rw [size] at cls
  simp only [source,String.toList_append,List.append_assoc]
  simp only [reader,Option.bind_eq_bind]
  rw [eat_ok,Option.bind_some, cls,Option.bind_some]
  rw [eat_ok,Option.bind_some,type_ok,Option.bind_some]
  rw [eat_ok,Option.bind_some,read_num _ "] = " _ (by decide),Option.bind_some]
  rw [eat_ok,Option.bind_some,parsed,Option.bind_some]
  rw [eat_ok,Option.bind_some,read_num _ terminal _ (by decide),Option.bind_some]
  rw [eat_ok,Option.bind_some,read_num _ result _ (by decide),Option.bind_some]
  rw [eat_ok,Option.bind_some,read_num _ finish _ (by decide),Option.bind_some]
  rw [eat_ok,Option.bind_some]
  simp

open GateStudy.PlainArrayProof GateStudy.PlainEmitProof

theorem tag_value (count : Usize) :
    ∃ n, selectors.table_tag count = .ok n ∧ n.val = PlainLayoutProof.tag count.val := by
  rw [selectors.table_tag]
  by_cases h : count ≤ 32768#usize
  · have le : count.val ≤ 32768 := by simpa using h
    exact ⟨32768#usize,by simp [h,PlainLayoutProof.tag,le]⟩
  · have gt : ¬ count.val ≤ 32768 := by simpa using h
    exact ⟨2147483648#usize,by simp [h,PlainLayoutProof.tag,gt]⟩

def install (a : Program) (t : Table) : Program :=
  { a with classes := t.classes.map UInt8.ofNat, data := t.cells, width := t.width, tag := t.tag }

/-- Decode the emitted table prefix before reading the native blocks.
    The input program supplies just the entry and the native code. -/
def load (a : Program) : Reader Program := fun xs => do
  let (t,rest) ← reader xs
  some (install a t,rest)

theorem roundtrip (keys : Slice U8) (cells : Slice Usize) (width count : Usize)
    (length : keys.val.length = 256) (size : count.val = cells.val.length)
    (out : String) :
    ∃ tag, ∃ text : String, selectors.table_tag count = .ok tag ∧
      selectors.plain_table buffer out keys cells width tag = .ok (out ++ text) ∧
      ∀ a tail, load a (text.toList ++ tail) =
        some ({a with
          classes := keys.val.map (fun b => UInt8.ofNat b.val),
          data := cells.val.map UScalar.val, width := width.val,
          tag := PlainLayoutProof.tag cells.val.length},tail) := by
  obtain ⟨n,h,e⟩ := tag_value count
  refine ⟨n,_,h,emitted keys cells width n out,?_⟩
  intro a tail
  unfold load
  rw [parsed_source _ (by simp [view,length])]
  simp [install,view,e,size,Function.comp_def]

end GateStudy.TableText

#print axioms GateStudy.TableText.roundtrip
