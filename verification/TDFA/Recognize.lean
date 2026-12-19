import TDFA.Language

namespace GateStudy.TDFA.Recognize
open Spec Spec.Path Spec.Regex Language

variable {r : Program}
abbrev PC (r : Program) := Fin r.size

/-- Epsilon reachability with the two boundary flags fixed. -/
inductive Eps (r : Program) (start stop : Bool) : PC r → PC r → Prop where
  | refl {q} : Eps r start stop q q
  | fork {q a b d v} (op : r.code q = .fork a b) (side : d = a ∨ d = b)
      (tail : Eps r start stop d v) : Eps r start stop q v
  | save {q s d v} (op : r.code q = .save s d)
      (tail : Eps r start stop d v) : Eps r start stop q v
  | beginPath {q d v} (op : r.code q = .beginPath d) (atStart : start = true)
      (tail : Eps r start stop d v) : Eps r start stop q v
  | endPath {q d v} (op : r.code q = .endPath d) (atEnd : stop = true)
      (tail : Eps r start stop d v) : Eps r start stop q v

variable {q d : PC r} {i : Nat} {p : Bytes}

def Accept (r : Program) (start stop : Bool) (q : PC r) :=
  ∃ v, Eps r start stop q v ∧ r.code v = .accept

def Move (r : Program) (start : Bool) (q : PC r) (b : UInt8) (d : PC r) :=
  ∃ v lo hi, Eps r start false q v ∧ r.code v = .byte lo hi d ∧ lo ≤ b ∧ b ≤ hi

def Can (r : Program) (q : PC r) (i : Nat) (p : Bytes) := ∃ n, Hit r q i p n

theorem Eps.prepend (walk : Eps r (decide (i = 0)) p.isEmpty q d)
    (next : Can r d i p) : Can r q i p := by
  generalize a : decide (i = 0) = start at walk
  generalize b : p.isEmpty = stop at walk
  induction walk with
  | refl => exact next
  | fork op side _ ih =>
    obtain ⟨_,h⟩ := ih next
    exact ⟨_,.fork op side h⟩
  | save op _ ih =>
    obtain ⟨_,h⟩ := ih next
    exact ⟨_,.save op h⟩
  | beginPath op begin _ ih =>
    obtain ⟨_,h⟩ := ih next
    obtain rfl := of_decide_eq_true (a.trans begin)
    exact ⟨_,.start op h⟩
  | endPath op stop _ ih =>
    obtain ⟨_,h⟩ := ih next
    obtain rfl := List.isEmpty_iff.mp (b.trans stop)
    exact ⟨_,.stop op h⟩

def First (r : Program) (q : PC r) (i : Nat) (p : Bytes) :=
  Accept r (decide (i = 0)) p.isEmpty q ∨
    ∃ b xs d, p = b::xs ∧ Move r (decide (i = 0)) q b d ∧ Can r d (i+1) xs

private theorem prior (f : ∀ {v}, Eps r (decide (i = 0)) p.isEmpty d v →
    Eps r (decide (i = 0)) p.isEmpty q v) (h : First r d i p) : First r q i p := by
  rcases h with ⟨v,path,ok⟩ | ⟨b,xs,w,rfl,⟨v,l,u,path,op,test⟩,next⟩
  · exact .inl ⟨v,f path,ok⟩
  · exact .inr ⟨b,xs,w,rfl,⟨v,l,u,f path,op,test⟩,next⟩

theorem first : Can r q i p ↔ First r q i p := by
  constructor
  · rintro ⟨n,h⟩
    induction h with
    | accept op => exact .inl ⟨_,.refl,op⟩
    | fork op side _ ih => exact prior (.fork op side ·) ih
    | save op _ ih => exact prior (.save op ·) ih
    | start op _ ih => exact prior (.beginPath op rfl ·) ih
    | stop op _ ih => exact prior (.endPath op rfl ·) ih
    | byte op test next => exact .inr ⟨_,_,_,rfl,⟨_,_,_,.refl,op,test⟩,_,next⟩
  · rintro (⟨v,path,ok⟩|⟨b,xs,w,rfl,⟨v,l,u,path,op,test⟩,_,next⟩)
    · exact path.prepend ⟨_,.accept ok⟩
    · exact Eps.prepend (p := b::xs) path ⟨_,.byte op test next⟩


/-- A finite set of pending instructions and a sticky acceptance bit.
    A fresh start is implicit even with no pending instructions. -/
structure State (r : Program) where
  pending : PC r → Prop
  done : Prop

def initial (r : Program) : State r := ⟨fun _ => False,False⟩

def offered (s : State r) (q : PC r) := s.pending q ∨ q = r.entry

def finish (start stop : Bool) (s : State r) :=
  s.done ∨ ∃ q, offered s q ∧ Accept r start stop q

def advance (start : Bool) (s : State r) (b : UInt8) : State r :=
  ⟨fun d => ∃ q, offered s q ∧ Move r start q b d,finish start false s⟩

def Future (r : Program) (i : Nat) (p : Bytes) :=
  ∃ j ≤ p.length, Can r r.entry (i+j) (p.drop j)

def Answer (s : State r) (i : Nat) (p : Bytes) :=
  s.done ∨ (∃ q, s.pending q ∧ Can r q i p) ∨ Future r i p

theorem now (s : State r) :
    Answer s i p ↔ s.done ∨ (∃ q, offered s q ∧ Can r q i p) ∨
      ∃ j ≤ p.length, 0 < j ∧ Can r r.entry (i+j) (p.drop j) := by
  constructor
  · rintro (done | ⟨q,w,h⟩ | ⟨j,le,h⟩)
    · exact .inl done
    · exact .inr (.inl ⟨q,.inl w,h⟩)
    · cases j with
      | zero => exact .inr (.inl ⟨_,.inr rfl,h⟩)
      | succ j => exact .inr (.inr ⟨_,le,by omega,h⟩)
  · rintro (done | ⟨q,w|rfl,h⟩ | ⟨j,le,_,h⟩)
    · exact .inl done
    · exact .inr (.inl ⟨q,w,h⟩)
    · exact .inr (.inr ⟨0,by omega,h⟩)
    · exact .inr (.inr ⟨j,le,h⟩)

theorem next (s : State r) (i : Nat) (b : UInt8) (p : Bytes) :
    Answer s i (b::p) ↔ Answer (advance (decide (i = 0)) s b) (i+1) p := by
  rw [now]
  constructor
  · rintro (done | ⟨q,w,h⟩ | ⟨j,le,pos,h⟩)
    · exact .inl (.inl done)
    · rcases first.mp h with ok | ⟨c,xs,d,eq,move,more⟩
      · exact .inl (.inr ⟨q,w,ok⟩)
      · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact .inr (.inl ⟨d,⟨q,w,move⟩,more⟩)
    · cases j with
      | zero => omega
      | succ j =>
        refine .inr (.inr ⟨j,by simpa using le,?_⟩)
        rwa [show i+1+j = i+(j+1) by omega]
  · rintro ((done|⟨q,w,h⟩) | ⟨d,⟨q,w,move⟩,more⟩ | ⟨j,le,h⟩)
    · exact .inl done
    · exact .inr (.inl ⟨q,w,first.mpr (.inl h)⟩)
    · exact .inr (.inl ⟨q,w,first.mpr (.inr ⟨b,p,d,rfl,move,more⟩)⟩)
    · refine .inr (.inr ⟨j+1,by simpa,by omega,?_⟩)
      rwa [show i+(j+1) = i+1+j by omega]

theorem end_iff (s : State r) (i : Nat) :
    Answer s i [] ↔ finish (decide (i = 0)) true s := by
  rw [now]
  have empty (q : PC r) : Can r q i [] ↔ Accept r (decide (i = 0)) true q := by
    rw [first]
    simp [First]
  simp [empty,finish]

theorem initial_iff (r : Program) (p : Bytes) :
    (search r p).isSome = true ↔ Answer (initial r) 0 p := by
  simp [search_iff,Answer,initial,Future,Can]

end GateStudy.TDFA.Recognize
