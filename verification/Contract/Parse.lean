import Contract.Literal

namespace GateStudy.Contract.Parse
open Predicate Literal

/-- Read only the Rust fragment printed by the native policy emitter.
    Correctness is required on its image, not on arbitrary Rust files. -/
def token : Reader Token
  | 't' :: 'r' :: 'u' :: 'e' :: xs => some (.yes,xs)
  | '(' :: xs => some (.left,xs)
  | ')' :: xs => some (.right,xs)
  | ' ' :: '&' :: '&' :: ' ' :: xs => some (.op true,xs)
  | ' ' :: '|' :: '|' :: ' ' :: xs => some (.op false,xs)
  | '_' :: 'c' :: 'l' :: 'a' :: 'i' :: 'm' :: 's' :: '.' :: name =>
    match name with
    | 's' :: 'u' :: 'b' :: 'j' :: 'e' :: 'c' :: 't' :: '(' :: xs => do
      let (value,')' :: rest) ← quoted xs | none
      return (.test (.subject value),rest)
    | 'c' :: 'o' :: 'n' :: 't' :: 'a' :: 'i' :: 'n' :: 's' :: '(' :: xs => do
      let (slot,',' :: ' ' :: ys) ← number 10 xs | none
      let (value,')' :: rest) ← quoted ys | none
      return (.test (.member slot value),rest)
    | _ => none
  | _ => none

theorem one (t : Token) (rest : List Char) :
    token ((spelling t).toList ++ rest) = some (t,rest) := by
  cases t with
  | yes | left | right => rfl
  | op b => cases b <;> rfl
  | test a =>
    cases a with
    | subject s =>
      simp only [spelling,String.toList_append,List.append_assoc]
      change token ("_claims.subject(".toList ++
        ((Native.quote s).toList ++ ')' :: rest)) = _
      generalize h : (Native.quote s).toList ++ ')' :: rest = cs
      have r := Literal.literal s (')' :: rest)
      rw [h] at r
      simp [token,r]
    | member i s =>
      simp only [spelling,String.toList_append,List.append_assoc]
      let tail := (Native.quote s).toList ++ ')' :: rest
      have r := decimal i ',' (' ' :: tail) (by decide)
      change token ("_claims.contains(".toList ++
        ((toString i).toList ++ ',' :: ' ' :: tail)) = _
      generalize h : (toString i).toList ++ ',' :: ' ' :: tail = cs
      rw [h] at r
      have q : quoted tail = some (s,')' :: rest) := Literal.literal _ _
      simp [token,r,q]

def tokens : Nat → Reader Code
  | 0, _ => none
  | fuel+1, xs =>
    match token xs with
    | none => match xs with
      | ',' :: '\n' :: rest => some ([],rest)
      | _ => none
    | some (t,tail) => do
      let (code,rest) ← tokens fuel tail
      return (t :: code,rest)

private theorem body (code : Code) (rest : List Char) (fuel : Nat) (room : code.length < fuel) :
    tokens fuel ((text code).toList ++ ',' :: '\n' :: rest) = some (code,rest) := by
  induction code generalizing fuel with
  | nil => cases fuel with
    | zero => omega
    | succ k => rfl
  | cons t ts ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have eq : text (t :: ts) = spelling t ++ text ts := by exact String.join_append (l := [spelling t]) (m := ts.map spelling)
      rw [eq,String.toList_append,List.append_assoc,tokens.eq_def]
      simp [one,ih k (by simpa using room)]

private theorem nonempty (t : Token) : 0 < (spelling t).toList.length := by
  cases t with
  | test a => cases a <;> simp [spelling]
  | op a => cases a <;> decide
  | _ => decide

private theorem size (ts : Code) : ts.length ≤ (text ts).toList.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have pos := nonempty t
    have eq : text (t :: ts) = spelling t ++ text ts := by exact String.join_append (l := [spelling t]) (m := ts.map spelling)
    rw [eq,String.toList_append,List.length_append,List.length_cons]
    omega

def arm : Reader Case
  | '(' :: xs => do
    let (i,',' :: ' ' :: ys) ← number 10 xs | none
    let (j,')' :: ' ' :: '=' :: '>' :: ' ' :: zs) ← number 10 ys | none
    let (code,rest) ← tokens zs.length zs
    return (⟨i,j,code⟩,rest)
  | _ => none

theorem row (c : Case) (rest : List Char) :
    arm ((line c).toList ++ rest) = some (c,rest) := by
  let zs := (text c.body).toList ++ ',' :: '\n' :: rest
  let ys := (toString c.provider).toList ++ ')' :: ' ' :: '=' :: '>' :: ' ' :: zs
  let xs := (toString c.id).toList ++ ',' :: ' ' :: ys
  have a : number 10 xs = some (c.id,',' :: ' ' :: ys) := decimal _ _ _ (by decide)
  have b : number 10 ys = some (c.provider,')' :: ' ' :: '=' :: '>' :: ' ' :: zs) :=
    decimal _ _ _ (by decide)
  have read : tokens zs.length zs = some (c.body,rest) :=
    body c.body rest zs.length (by have := size c.body; simp [zs]; omega)
  simp only [line,String.toList_append,List.append_assoc]
  change arm ('(' :: xs) = _
  simp only [arm,a,Option.bind_eq_bind,Option.bind_some,b,read]
  rfl


def arms : Nat → List Char → Option (List Case)
  | 0, _ => none
  | fuel+1, xs =>
    match arm xs with
    | none => if xs = Native.matchFooter.toList then some [] else none
    | some (c,tail) => (arms fuel tail).map (c :: ·)

def rows (cs : List Case) := (String.join (cs.map line)).toList ++ Native.matchFooter.toList

private theorem cons (c : Case) (cs : List Case) :
    rows (c :: cs) = (line c).toList ++ rows cs := by
  simp [rows,String.toList_join]

theorem decode_rows (cs : List Case) (fuel : Nat) (room : cs.length < fuel) :
    arms fuel (rows cs) = some cs := by
  induction cs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ k =>
      have stop : arm (rows []) = none := by rfl
      rw [arms,stop]
      exact ite_eq_left rfl
  | cons c cs ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      rw [cons,arms,row]
      simp [ih k (by simpa using room)]

private theorem enough (cs : List Case) : cs.length < (rows cs).length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have pos : 0 < (line c).toList.length := by
      simp [line]
      have h : (toString "(").toList.length = 1 := rfl
      omega
    rw [cons,List.length_append,List.length_cons]
    omega

def source (cs : List Char) : Option (List Case) :=
  let header := Native.matchHeader.toList
  if cs.take header.length = header then
    let tail := cs.drop header.length
    arms tail.length tail
  else if cs = Native.emptyModule.toList then some [] else none

def parse (file : ByteArray) := (String.fromUTF8? file).bind fun s => source s.toList

theorem roundtrip (cs : List Case) : parse (Predicate.file cs) = some cs := by
  have utf (s : String) : String.fromUTF8? s.toUTF8 = some s := by
    have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
    simp only [String.fromUTF8?,h,↓reduceDIte]
    rfl
  rw [parse,file,utf,Option.bind_some]
  cases cs with
  | nil =>
    change source Native.emptyModule.toList = some []
    have short : Native.emptyModule.toList.length < Native.matchHeader.toList.length := by
      simp only [String.length_toList,Native.emptyModule,Native.matchHeader,String.length_append,Nat.add_assoc,Nat.add_lt_add_iff_left]
      decide
    have ne : Native.emptyModule.toList.take Native.matchHeader.toList.length ≠
        Native.matchHeader.toList := by
      intro h
      have e := congrArg List.length h
      rw [List.length_take] at e
      omega
    simp [source,ne]
  | cons c cs =>
    simp only [Native.moduleSource,List.map_cons,List.isEmpty_cons,Bool.false_eq_true,
      ↓reduceIte,String.toList_append,List.append_assoc]
    change source (Native.matchHeader.toList ++ rows (c :: cs)) = _
    simp [source,decode_rows _ _ (enough (c :: cs))]

end GateStudy.Contract.Parse
