import Shared.ModuleProof
import Contract.Literal

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.ModuleProof GateStudy.EmitterProof
open GateStudy.Contract.Literal GateStudy.selectors
namespace GateStudy.RangeProof

abbrev Piece := Usize × Usize
def interval (p : Piece) := List.range' p.1.val (p.2.val + 1 - p.1.val)
def atom (p : Piece) := toString p.1.val ++
  if p.1 = p.2 then "" else "..=" ++ toString p.2.val
def spell : List Piece → String
  | [] => ""
  | p :: ps => atom p ++ if ps.isEmpty then "" else "|" ++ spell ps

def separator (first : Bool) := if first then "" else "|"

theorem part (out : String) (first : Bool) (a b : Usize) :
    ranges.part buffer out first a b = .ok (out ++ separator first ++ atom (a,b)) := by
  cases first <;> by_cases h : a = b <;>
    simp [ranges.part, buffer, decode_toStr, separator,atom,h,String.append_assoc]

def ends (p : Piece) := p.1.val ≤ p.2.val

def readOne : Reader (List Nat) := fun text => do
  let (a,tail) ← number 10 text
  match tail with
  | '.' :: '.' :: '=' :: rest =>
      let (b,remain) ← number 10 rest
      if a ≤ b then some (List.range' a (b+1-a),remain) else none
  | _ => some ([a],tail)

def read : Nat → Reader (List Nat)
  | 0, _ => none
  | n+1, cs => do
      let (xs,ys) ← readOne cs
      match ys with
      | '|' :: zs =>
          let (more,tail) ← read n zs
          some (xs ++ more,tail)
      | _ => some (xs,ys)

private theorem one (i : Usize) : interval (i,i) = [i.val] := by
  simp [interval, List.range'_succ]

private theorem dec (n : Nat) (c : Char) (xs : List Char) (h : digit 10 c = false) :
    number 10 (Nat.toDigits 10 n ++ c :: xs) = some (n,c :: xs) := by
  simpa using decimal n c xs h

theorem parseOne (p : Piece) (well : ends p) (c : Char) (cs : List Char)
    (stop : digit 10 c = false) (dot : c ≠ '.') :
    readOne ((atom p).toList ++ c :: cs) = some (interval p,c :: cs) := by
  obtain ⟨a,b⟩ := p
  change a.val ≤ b.val at well
  by_cases eq : a = b
  · subst b; simp [readOne, atom,dec a.val c cs stop,one]; split <;> simp_all
  · have num := dec a.val '.' ('.' :: '=' :: (Nat.toDigits 10 b.val ++ c :: cs)) (by decide)
    simp [readOne, atom, eq, num, dec b.val c cs stop, interval, well]

theorem parse (ps : List Piece) (well : ∀ p ∈ ps, ends p) (ne : ps ≠ [])
    (fuel : Nat) (enough : ps.length ≤ fuel) (c : Char) (cs : List Char)
    (arrow : c = ' ' ∨ c = '=') :
    read fuel ((spell ps).toList ++ c :: cs) = some (ps.flatMap interval,c :: cs) := by
  induction ps generalizing fuel with
  | nil => contradiction
  | cons p ps ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp well
      cases ps with
      | nil =>
        have h := parseOne p valid c cs (by rcases arrow with rfl|rfl <;> decide)
          (by rcases arrow with rfl|rfl <;> decide)
        rcases arrow with rfl|rfl <;> simp [read,spell,h]
      | cons q qs =>
        have h := parseOne p valid '|' ((spell (q::qs)).toList ++ c :: cs) (by decide) (by decide)
        have t := ih rest (by simp) fuel (by simpa using enough)
        rw [read,spell]
        simp [h,t]
private theorem extend {a b c : Usize} (ordered : a.val ≤ b.val) (eq : c.val = b.val + 1) :
    interval (a,c) = interval (a,b) ++ [c.val] := by
  unfold interval
  rw [show c.val + 1 - a.val = (b.val + 1 - a.val) + 1 from by omega, List.range'_concat]
  simp [show a.val + (b.val + 1 - a.val) = c.val from by omega]

private theorem succ (b : Usize) (space : b.val < Usize.max) :
    ∃ c : Usize, (b + 1#usize : Result Usize) = .ok c ∧ c.val = b.val + 1 := by
  change ∃ c, UScalar.add b 1#usize = Result.ok c ∧ _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  split <;> simp_all [Usize.max, Usize.numBits]; omega

private theorem loop (s : Slice Usize) (out : String) (first : Bool) (a b i : Usize)
    (xs : List Usize) (tail : s.val.drop i.val = xs)
    (ordered : a.val ≤ b.val) (room : b.val < Usize.max)
    (bounded : ∀ x ∈ xs, x.val < Usize.max) :
    ∃ w flag l r ps, ranges.lower_loop buffer out s first a b i = .ok (w,flag,l,r) ∧
      ps ≠ [] ∧ (∀ p ∈ ps, ends p) ∧ ps.length ≤ xs.length + 1 ∧
      ps.flatMap interval = interval (a,b) ++ xs.map UScalar.val ∧
      w ++ separator flag ++ atom (l,r) = out ++ separator first ++ spell ps := by
  induction xs generalizing out first a b i with
  | nil =>
    have stop : ¬ i < s.len := by simpa using tail
    rw [ranges.lower_loop.eq_def]
    exact ⟨out,first,a,b,[(a,b)],by simp [stop,ends,ordered,spell]⟩
  | cons x xs ih =>
    obtain ⟨lt,at_i,j,add,rest⟩ := slice_step tail
    obtain ⟨c,inc,eq⟩ := succ b room
    obtain ⟨room_x,small⟩ := List.forall_mem_cons.mp bounded
    rw [ranges.lower_loop.eq_def]
    simp only [ite_eq_left lt, at_i, inc, bind_ok]
    by_cases same : x = c
    · subst x
      obtain ⟨w,f,l,r,ps,h,ne,valid,len,complete,printed⟩ :=
        ih out first a c j rest (by omega) room_x small
      refine ⟨w,f,l,r,ps,by simpa [add] using h,ne,valid,?_,?_,printed⟩
      · simp; omega
      · rw [complete, extend ordered eq]; simp
    · obtain ⟨w,f,l,r,ps,h,ne,valid,len,complete,printed⟩ :=
        ih (out ++ separator first ++ atom (a,b)) false x x j rest (Nat.le_refl _) room_x small
      have diff : (x != c) = true := bne_iff_ne.mpr same
      refine ⟨w,f,l,r,(a,b)::ps,?_,by simp, List.forall_mem_cons.mpr ⟨ordered,valid⟩,?_,?_,?_⟩
      · simpa [diff, part, add] using h
      · simpa using len
      · simp [complete,one]
      · rw [printed, spell]; simp [ne,separator,String.append_assoc]

/-- Exact emitted text, including the behavior for empty keys. -/
theorem ranges_correct (s : Slice Usize) (out : String)
    (bounded : ∀ b ∈ s.val, b.val < Usize.max) :
    ∃ ps, ranges.lower buffer out s = .ok (out ++ spell ps) ∧
      (∀ p ∈ ps, ends p) ∧ ps.length ≤ s.val.length ∧
      ps.flatMap interval = s.val.map UScalar.val := by
  unfold ranges.lower core.slice.Slice.is_empty
  cases h : s.val with
  | nil => exact ⟨[],by simp [h,spell]⟩
  | cons x xs =>
    rw [h] at bounded
    obtain ⟨b,small⟩ := List.forall_mem_cons.mp bounded
    have at0 : s.index_usize 0#usize = .ok x := read_at (by simp [h])
    obtain ⟨w,f,l,r,ps,step,_,valid,len,complete,printed⟩ :=
      loop s out true x x 1#usize xs (by simp [h]) (Nat.le_refl _) b small
    have nonempty : s.length ≠ 0 := by simp [h]
    refine ⟨ps,?_,valid,len,by simpa [one] using complete⟩
    simp only [nonempty, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, at0, step,part]
    change Result.ok (w ++ separator f ++ atom (l,r)) = _
    rw [printed]; simp [separator]

/-- Plain and tagged match arms have different arrow spacing. Preserve
    both continuations, even for keys with duplicates or decreasing runs. -/
theorem roundtrip (s : Slice Usize) (out : String) (nonempty : s.val ≠ [])
    (bounded : ∀ b ∈ s.val, b.val < Usize.max) :
    ∃ text : String, ranges.lower buffer out s = .ok (out ++ text) ∧
      ∀ fuel ≥ s.val.length, ∀ c cs, c = ' ' ∨ c = '=' →
        read fuel (text.toList ++ c :: cs) = some (s.val.map UScalar.val,c :: cs) := by
  obtain ⟨ps,run,valid,len,complete⟩ := ranges_correct s out bounded
  have ne : ps ≠ [] := by intro h; simp [h,nonempty] at complete
  refine ⟨_,run,?_⟩
  intro fuel enough c cs arrow
  rw [← complete]
  exact parse ps valid ne fuel (Nat.le_trans len enough) c cs arrow

end GateStudy.RangeProof

#print axioms GateStudy.RangeProof.ranges_correct
#print axioms GateStudy.RangeProof.roundtrip
