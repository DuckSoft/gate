import Shared.PlanProof

open GateStudy.Contract.Literal GateStudy.PlanProof
namespace GateStudy.PlanText

def item : Reader Piece
  | 'P'::'i'::'e'::'c'::'e'::':'::':'::'T'::'e'::'x'::'t'::'('::xs => do
    let (s,')'::','::rest) ← quoted xs | none
    return (.text s,rest)
  | 'P'::'i'::'e'::'c'::'e'::':'::':'::'G'::'r'::'o'::'u'::'p'::'('::xs => do
    let (k,')'::','::rest) ← number 10 xs | none
    return (.group k,rest)
  | _ => none

def pieces : Nat → Reader Plan
  | 0, _ => none
  | _+1, ']'::')'::','::rest => some ([],rest)
  | fuel+1, xs => do
    let (p,ys) ← item xs
    let (ps,rest) ← pieces fuel ys
    return (p::ps,rest)

def rows : Nat → Reader Plans
  | 0, _ => none
  | _+1, ']'::' '::'}'::rest => some ([],rest)
  | fuel+1, 'N'::'o'::'n'::'e'::','::rest => (rows fuel rest).map fun (ps,ys) => (none :: ps,ys)
  | fuel+1, 'S'::'o'::'m'::'e'::'('::'&'::'['::xs => do
    let (ps,rest) ← pieces fuel xs
    let (ts,ys) ← rows fuel rest
    return (some ps :: ts,ys)
  | _, _ => none

def read (text : String) : Option Plans := do
  let (ts,[]) ← rows (text.length + 1) (text.toList ++ [']',' ','}']) | none
  return ts

theorem item_ok (p : Piece) (rest : List Char) :
    item ((argument p).toList ++ (')'::','::rest)) = some (p,rest) := by
  cases p with
  | text s =>
    simp only [argument,String.toList_append,List.append_assoc]
    change (do
      let (s,')'::','::tail) ← quoted ((Native.quote s).toList ++ (')'::','::rest)) | none
      pure (Piece.text s,tail)) = _
    rw [literal]
    rfl
  | group n =>
    simp only [argument,String.toList_append,List.append_assoc]
    change (do
      let (k,')'::','::tail) ← number 10 ((toString n).toList ++ (')'::','::rest)) | none
      pure (Piece.group k,tail)) = _
    rw [decimal _ _ _ (by decide)]
    rfl

theorem pieces_ok (ps : Plan) (fuel : Nat) (room : (items ps).length < fuel) (tail : List Char) :
    pieces fuel ((items ps).toList ++ (']'::')'::','::tail)) = some (ps,tail) := by
  induction ps generalizing fuel with
  | nil => cases fuel with
    | zero => omega
    | succ => rfl
  | cons p ps ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [items,String.length_append,show "),".length = 2 from rfl] at room
      simp only [items,String.toList_append,List.append_assoc]
      have starts (xs : List Char) :
          pieces (n+1) ((argument p).toList ++ xs) = (do
            let (v,ys) ← item ((argument p).toList ++ xs)
            let (vs,rest) ← pieces n ys
            pure (v::vs,rest)) := by cases p <;> simp only [argument,String.toList_append] <;> rfl
      rw [starts]
      simp only [show "),".toList = [')',','] from rfl,List.cons_append,List.nil_append,
        item_ok,Option.bind_eq_bind,Option.bind_some,ih n (by omega),pure]

theorem rows_ok (ts : Plans) (fuel : Nat) (room : (render ts).length < fuel) (tail : List Char) :
    rows fuel ((render ts).toList ++ (']'::' '::'}'::tail)) = some (ts,tail) := by
  induction ts generalizing fuel with
  | nil => cases fuel with
    | zero => omega
    | succ => rfl
  | cons p ts ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      cases p with
      | none =>
        simp only [render,String.length_append,show "None,".length = 5 from rfl] at room
        simp only [render,String.toList_append,List.append_assoc]
        change ((rows n ((render ts).toList ++ (']'::' '::'}'::tail))).map fun (ps,ys) => (none :: ps,ys)) = _
        rw [ih n (by omega)]
        rfl
      | some ps =>
        simp only [render,String.length_append,show "Some(&[".length = 7 from rfl,
          show "]),".length = 3 from rfl] at room
        simp only [render,String.toList_append,List.append_assoc]
        change (do
          let (v,rest) ← pieces n ((items ps).toList ++ (']'::')'::','::((render ts).toList ++ (']'::' '::'}'::tail))))
          let (ts,ys) ← rows n rest
          return (some v :: ts,ys)) = _
        simp only [pieces_ok ps n (by omega),Option.bind_eq_bind,Option.bind_some,ih n (by omega),pure]

theorem roundtrip (ts : Plans) : read (render ts) = some ts := by
  unfold read
  rw [rows_ok _ _ (by omega)]
  rfl

inductive Generated : String → Prop where
  | write {out} (s : Aeneas.Std.Slice (Option generator.plans.Template))
      (call : generator.plans.write EmitterProof.writer "" s = .ok out) : Generated out

theorem framed {out : String} (h : Generated out) (tail : List Char) :
    ∃ ts, rows ((out.toList ++ (']'::' '::'}'::tail)).length + 1) (out.toList ++ (']'::' '::'}'::tail)) =
      some (ts,tail) := by
  cases h with
  | write s call =>
    rw [emitted call]
    exact ⟨_,rows_ok _ _ (by simp [String.length_toList]) _⟩

def Closed (s : String) : Prop := (read s).isSome

theorem closed {out : String} (h : Generated out) : Closed out := by
  cases h with
  | write s call => simp [Closed,emitted call,roundtrip]

end GateStudy.PlanText
#print axioms GateStudy.PlanText.roundtrip
#print axioms GateStudy.PlanText.closed
#print axioms GateStudy.PlanText.framed
