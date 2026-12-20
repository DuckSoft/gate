import Emit.LexProof

open GateStudy.Contract.Literal GateStudy.TableText
namespace GateStudy.ByteText

/-- Contract for std::ascii::escape_default on a single byte. -/
def escape (b : UInt8) : List Char :=
  let n := b.toNat
  if n = 9 then ['\\','t']
  else if n = 10 then ['\\','n']
  else if n = 13 then ['\\','r']
  else if n = 34 ∨ n = 39 ∨ n = 92 then ['\\',Char.ofNat n]
  else if 32 ≤ n ∧ n ≤ 126 then [Char.ofNat n]
  else ['\\','x',(n / 16).digitChar,(n % 16).digitChar]

def short : Char → Option UInt8
  | 't' => some 9
  | 'n' => some 10
  | 'r' => some 13
  | '"' => some 34
  | '\'' => some 39
  | '\\' => some 92
  | _ => none

def hex (a b : Char) : Option UInt8 :=
  if digit 16 a && digit 16 b then some (UInt8.ofNat (16 * value a + value b))
  else none

def raw (c : Char) : Option UInt8 :=
  if 32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '"' ∧ c ≠ '\\' then some (UInt8.ofNat c.toNat)
  else none

def one : Reader UInt8
  | [] => none
  | c::cs =>
    if c = '\\' then
      match cs with
      | [] => none
      | k::xs =>
        if k = 'x' then
          match xs with
          | a::b::ys => (hex a b).map fun v => (v,ys)
          | _ => none
        else (short k).map fun v => (v,xs)
    else (raw c).map fun v => (v,cs)

private theorem append_ok {xs : List Char} {b : UInt8} (success : one xs = some (b,[]))
    (tail : List Char) : one (xs ++ tail) = some (b,tail) := by
  cases xs with
  | nil => simp [one] at success
  | cons c cs =>
    by_cases slash : c = '\\'
    · subst c
      cases cs with
      | nil => simp [one] at success
      | cons k ks =>
        by_cases x : k = 'x'
        · subst k
          cases ks with
          | nil => simp [one] at success
          | cons h rest =>
            cases rest with
            | nil => simp [one] at success
            | cons l ys =>
              cases eq : hex h l <;> simp [one,eq] at success
              obtain ⟨rfl,rfl⟩ := success
              simp [one,eq]
        · cases eq : short k <;> simp [one,x,eq] at success
          obtain ⟨rfl,rfl⟩ := success
          simp [one,x,eq]
    · cases eq : raw c <;> simp [one,slash,eq] at success
      obtain ⟨rfl,rfl⟩ := success
      simp [one,slash,eq]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem alphabet : ∀ n : Fin 256,
    one (escape (UInt8.ofNat n.val)) = some (UInt8.ofNat n.val,[]) := by decide

theorem byte (b : UInt8) (tail : List Char) :
    one (escape b ++ tail) = some (b,tail) := by
  apply append_ok
  simpa using alphabet ⟨b.toNat,b.toNat_lt⟩

def body : Nat → Reader (List UInt8)
  | 0, _ => none
  | n+1, xs => do
    if xs.head? = some '"' then
      let tail ← eat "\";\n" xs
      return ([],tail)
    let (b,rest) ← one xs
    let (bs,tail) ← body n rest
    return (b::bs,tail)

theorem body_ok (bs : List UInt8) (fuel : Nat) (bound : bs.length < fuel) (tail : List Char) :
    body fuel (bs.flatMap escape ++ ("\";\n".toList ++ tail)) = some (bs,tail) := by
  induction bs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n =>
      have hd : ("\";\n".toList ++ tail).head? = some '"' := rfl
      simp only [body,List.flatMap_nil,List.nil_append,hd,↓reduceIte,eat_ok,Option.bind_eq_bind,
        Option.bind_some,pure]
  | cons b bs ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have hd (xs : List Char) : (escape b ++ xs).head? ≠ some '"' := by
        have ok := byte b xs
        cases eq : escape b ++ xs with
        | nil => simp
        | cons c cs =>
          intro h
          have hc : c = '"' := by simpa using h
          subst c
          rw [eq] at ok
          simp [one,raw] at ok
      simp only [List.length_cons] at bound
      simp only [body,List.flatMap_cons,List.append_assoc,hd,↓reduceIte,byte,Option.bind_eq_bind,
        Option.bind_some,ih n (by omega),pure]

private theorem room (bs : List UInt8) : bs.length ≤ (bs.flatMap escape).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have nonempty : escape b ≠ [] := by
      intro e
      have h := byte b []
      simp [one,e] at h
    have := List.length_pos_iff.mpr nonempty
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

def start := "static DATA:&[u8]=b\""

def literal (bs : List UInt8) :=
  start ++ String.ofList (bs.flatMap escape) ++ "\";\n"

def data : Reader (List UInt8) := fun xs => do
  let rest ← eat start xs
  body rest.length rest

theorem data_ok (bs : List UInt8) (tail : List Char) :
    data ((literal bs).toList ++ tail) = some (bs,tail) := by
  have size : bs.length < (bs.flatMap escape ++ ("\";\n".toList ++ tail)).length := by
    rw [List.length_append,List.length_append]
    have := room bs
    have k : "\";\n".toList.length = 3 := rfl
    omega
  simp only [data,literal,String.toList_append,String.toList_ofList,List.append_assoc,eat_ok,
    Option.bind_eq_bind,Option.bind_some,body_ok bs _ size]

def cellStart :=
  "#[inline]\nfn cell(index:usize)->(usize,usize) {\n    let mut bytes = [0u8; 8];\n    bytes[.."
def cellChunk := "].copy_from_slice(&DATA.as_chunks::<"
def cellValue := ">().0[index]);\n    let value = u64::from_le_bytes(bytes);\n    ((value & "
def cellHigh := ") as usize,(value >> "
def cellEnd := ") as usize)\n}\n"

structure Cells where
  bytes : List UInt8
  size : Nat
  shift : Nat

def source (c : Cells) :=
  literal c.bytes ++ cellStart ++ toString c.size ++ cellChunk ++ toString c.size ++
  cellValue ++ toString (2 ^ c.shift - 1) ++ cellHigh ++ toString c.shift ++ cellEnd

def read : Reader Cells := fun xs => do
  let (bytes,rest) ← data xs
  let rest ← eat cellStart rest
  let (size,rest) ← LexProof.untilText cellChunk rest
  let (width,rest) ← LexProof.untilText cellValue rest
  let (mask,rest) ← LexProof.untilText cellHigh rest
  let (shift,tail) ← LexProof.untilText cellEnd rest
  if size = width ∧ mask = 2 ^ shift - 1 then return (⟨bytes,size,shift⟩,tail)
  else none

theorem roundtrip (c : Cells) (tail : List Char) :
    read ((source c).toList ++ tail) = some (c,tail) := by
  simp only [read,source,String.toList_append,List.append_assoc,data_ok,eat_ok,Option.bind_eq_bind,
    Option.bind_some,LexProof.until_ok cellChunk _ _ (by decide),
    LexProof.until_ok cellValue _ _ (by decide),LexProof.until_ok cellHigh _ _ (by decide),
    LexProof.until_ok cellEnd _ _ (by decide),and_self,↓reduceIte,pure]

end GateStudy.ByteText
#print axioms GateStudy.ByteText.byte
#print axioms GateStudy.ByteText.roundtrip
