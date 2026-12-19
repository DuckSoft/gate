import Std

/- The input is the path component after URI parsing. All offsets in the
   selector are byte offsets into the normalized output, never the query. -/
namespace GateStudy.Spec.Path

abbrev Bytes := List UInt8

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def hex (n : Nat) : UInt8 := UInt8.ofNat (if n < 10 then n + 48 else n + 55)

def digit (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else none

def escape (b : UInt8) : Bytes := [37, hex (b.toNat / 16), hex (b.toNat % 16)]

/-- Configuration literals only encode non-ASCII bytes. -/
def literal (s : String) : Bytes :=
  (bytes s).flatMap fun b => if b < 128 then [b] else escape b

def unreserved (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
    [45, 46, 95, 126].contains b

def plain (b : UInt8) : Bool :=
  33 ≤ b && b ≤ 126 && ![35, 37, 63, 92].contains b

def encoded (b : UInt8) : Bool :=
  32 ≤ b && ![37, 47, 92, 127].contains b && !unreserved b

def decode (a b : UInt8) : Option UInt8 := do
  return UInt8.ofNat (16 * (← digit a) + (← digit b))

-- A token retains whether it must be printed as a percent escape.
inductive Token where
  | raw (b : UInt8)
  | pct (b : UInt8)

def Token.print : Token → Bytes
  | .raw b => [b]
  | .pct b => escape b

def Token.valid : Token → Bool
  | .raw b => plain b
  | .pct b => encoded b

def scan : Bytes → Option (List Token)
  | [] => some []
  | b :: bs =>
    if b = 37 then
      match bs with
      | a :: c :: rest => do
        let v ← decode a c
        return (if unreserved v then .raw v else .pct v) :: (← scan rest)
      | _ => none
    else do
      return (if b < 128 then .raw b else .pct b) :: (← scan bs)

def shape (p : Bytes) : Bool :=
  p.head? == some 47 && !(p.zip p.tail).contains (47, 47) &&
  ((p.drop 1).splitOn 47).all fun part => part != [46] && part != [46, 46]

def canon (input : Bytes) : Option Bytes := do
  let ts ← scan input
  let p := ts.flatMap Token.print
  if ts.all Token.valid && shape p then some p else none

def Canonical (p : Bytes) : Prop := canon p = some p

private theorem digit_hex (n : Nat) (h : n < 16) : digit (hex n) = some n := by
  simp only [digit, hex, UInt8.toNat_ofNat']
  split <;> grind

private theorem decode_hex (b : UInt8) :
    decode (hex (b.toNat / 16)) (hex (b.toNat % 16)) = some b := by
  have lt : b.toNat < 256 := b.toNat_lt
  simp only [decode, digit_hex _ (show b.toNat / 16 < 16 by omega),
    digit_hex _ (show b.toNat % 16 < 16 by omega), Option.bind_eq_bind, Option.bind, pure, Nat.div_add_mod]
  rw [UInt8.ofNat_toNat]

private theorem roundtrip (ts : List Token) (ok : ts.all Token.valid) :
    scan (ts.flatMap Token.print) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨token, tail⟩ := Bool.and_eq_true_iff.mp ok
    cases t with
    | raw b =>
      simp [Token.valid, plain] at token
      have ne : b ≠ 37 := by grind
      have lt : b < 128 := UInt8.lt_iff_toNat_lt.mpr
        (Nat.lt_of_le_of_lt (UInt8.le_iff_toNat_le.mp token.1.2) (by decide))
      change scan (b :: ts.flatMap Token.print) = _
      unfold scan
      simp [ne, lt, ih tail]
    | pct b =>
      have h : unreserved b = false := by
        simp [Token.valid, encoded] at token
        exact token.2
      simp [Token.print, escape, scan, decode_hex, ih tail, h]

def graphic (b : UInt8) : Bool := 33 ≤ b && b ≤ 126

private theorem hex_graphic (n : Nat) (h : n < 16) : graphic (hex n) := by
  simp only [graphic, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
    hex, UInt8.toNat_ofNat', UInt8.toNat_ofNat]
  split <;> omega

private theorem print_graphic (ts : List Token) (ok : ts.all Token.valid) :
    (ts.flatMap Token.print).all graphic := by
  rw [List.all_flatMap]
  apply List.all_eq_true.mpr
  intro t mem
  have ht := List.all_eq_true.mp ok t mem
  cases t with
  | raw b =>
    simp [Token.valid, plain] at ht
    simp [Token.print, graphic, ht.1]
  | pct b =>
    have lt : b.toNat < 256 := b.toNat_lt
    simp [Token.print, escape, hex_graphic _ (show b.toNat / 16 < 16 by omega),
      hex_graphic _ (show b.toNat % 16 < 16 by omega), show graphic 37 = true by decide]

theorem canonical_of_success {input p : Bytes} (h : canon input = some p) :
    Canonical p ∧ shape p ∧ p.all graphic := by
  unfold canon at h
  cases e : scan input with
  | none => simp [e] at h
  | some ts =>
    simp only [e, Option.bind_eq_bind, Option.bind] at h
    split at h
    · rename_i ok
      cases h
      obtain ⟨valid, validShape⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨?_, validShape, print_graphic ts valid⟩
      unfold Canonical canon
      rw [roundtrip ts valid]
      simp only [Option.bind_eq_bind, Option.bind, ok, ite_true]
    · contradiction

end GateStudy.Spec.Path
