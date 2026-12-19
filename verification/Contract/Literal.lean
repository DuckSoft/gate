import Contract.Predicate

namespace GateStudy.Contract.Literal

abbrev Reader (α : Type) := List Char → Option (α × List Char)

def value (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else 16

def digit (base : Nat) (c : Char) := decide (value c < base)

def number (base : Nat) : Reader Nat := fun cs =>
  let ds := cs.takeWhile (digit base)
  if ds.isEmpty then none else
    some (ds.foldl (fun n c => n * base + value c) 0,cs.dropWhile (digit base))

private theorem digit_eq {d : Nat} (small : d < 16) : value d.digitChar = d := by
  have all : ∀ n : Fin 16, value n.val.digitChar = n.val := by decide
  exact all ⟨d,small⟩

private theorem digits (n b : Nat) (lo : 1 < b) (hi : b ≤ 16) :
    (∀ c ∈ Nat.toDigits b n, digit b c = true) ∧
    (Nat.toDigits b n).foldl (fun m c => m * b + value c) 0 = n := by
  rw [Nat.toDigits_eq_ite lo]
  split
  · rename_i lt
    simp [digit,digit_eq (Nat.lt_of_lt_of_le lt hi),lt]
  · rename_i ge
    have rem := Nat.mod_lt n (by omega : 0 < b)
    have ih := digits (n / b) b lo hi
    constructor
    · intro c hc
      rcases List.mem_append.mp hc with h|h
      · exact ih.1 c h
      obtain rfl := List.mem_singleton.mp h
      simp [digit,digit_eq (Nat.lt_of_lt_of_le rem hi),rem]
    · rw [List.foldl_append,ih.2,List.foldl_cons,List.foldl_nil,digit_eq (Nat.lt_of_lt_of_le rem hi),
        Nat.mul_comm,Nat.div_add_mod]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) lo

theorem number_digits (n b : Nat) (lo : 1 < b) (hi : b ≤ 16)
    (stop : Char) (rest : List Char) (endDigit : digit b stop = false) :
    number b (Nat.toDigits b n ++ stop :: rest) = some (n,stop :: rest) := by
  obtain ⟨ok,val⟩ := digits n b lo hi
  rw [number,List.takeWhile_append_of_pos ok,List.dropWhile_append_of_pos ok]
  simp [List.takeWhile,List.dropWhile,endDigit,Nat.toDigits_ne_nil,val]

theorem decimal (n : Nat) (stop : Char) (rest : List Char) (endDigit : digit 10 stop = false) :
    number 10 ((toString n).toList ++ stop :: rest) = some (n,stop :: rest) := by
  rw [Nat.toString_eq_ofList_toDigits,String.toList_ofList]
  exact number_digits n 10 (by decide) (by decide) stop rest endDigit

def escaped : Reader Char
  | '"' :: xs => some ('"',xs)
  | '\\' :: xs => some ('\\',xs)
  | 'u' :: '{' :: xs => do
    let (n,'}' :: rest) ← number 16 xs | none
    let c := Char.ofNat n
    if c.toNat = n then some (c,rest) else none
  | _ => none

def stringBody : Nat → Reader (List Char)
  | 0, _ => none
  | _+1, [] => none
  | _+1, '"' :: xs => some ([],xs)
  | fuel+1, '\\' :: xs => do
    let (c,tail) ← escaped xs
    let (cs,rest) ← stringBody fuel tail
    return (c :: cs,rest)
  | fuel+1, c :: xs => do
    let (cs,rest) ← stringBody fuel xs
    return (c :: cs,rest)

def quoted : Reader String
  | '"' :: xs => (stringBody xs.length xs).map (fun (cs,rest) => (String.ofList cs,rest))
  | _ => none

def chars (s : List Char) := s.flatMap (fun c => (Native.escape c).toList)

private theorem push (c : Char) (xs rest tail : List Char) (fuel : Nat)
    (more : stringBody fuel xs = some (rest,tail)) :
    stringBody (fuel+1) ((Native.escape c).toList ++ xs) = some (c :: rest,tail) := by
  unfold Native.escape
  split
  · rename_i special
    simp at special
    rcases special with rfl|rfl <;>
      simp [stringBody,escaped,more]
  · rename_i normal
    simp at normal
    split
    · simp [stringBody,normal,more]
    · have num := number_digits c.toNat 16 (by decide) (by decide) '}' xs (by decide)
      simp [String.toList_append,stringBody,escaped,num,more]


private theorem size (xs : List Char) : xs.length ≤ (chars xs).length := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    have pos : 0 < (Native.escape c).toList.length := by
      unfold Native.escape
      split
      · simp
      · split <;> simp
    rw [show chars (c :: xs) = (Native.escape c).toList ++ chars xs from rfl,
      List.length_append,List.length_cons]
    omega

private theorem body (xs rest : List Char) (fuel : Nat) (room : xs.length < fuel) :
    stringBody fuel (chars xs ++ '"' :: rest) = some (xs,rest) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ k => rfl
  | cons c xs ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      rw [show chars (c :: xs) = (Native.escape c).toList ++ chars xs from rfl,List.append_assoc]
      exact push c _ _ _ k (ih k (by simpa using room))

private theorem fold (xs : List Char) (s : String) :
    (xs.foldl (fun str c => str ++ Native.escape c) s).toList = s.toList ++ chars xs := by
  induction xs generalizing s with
  | nil => simp [chars]
  | cons c xs ih => simp [ih,chars]

theorem literal (s : String) (rest : List Char) :
    quoted ((Native.quote s).toList ++ rest) = some (s,rest) := by
  rw [Native.quote,String.toList_push,String.foldl_eq_foldl_toList,fold]
  change quoted ((['"'] ++ chars s.toList ++ ['"']) ++ rest) = _
  simp only [List.append_assoc,List.nil_append,List.cons_append,quoted]
  rw [body _ _ _ (by simp; have := size s.toList; omega)]
  simp

end GateStudy.Contract.Literal
