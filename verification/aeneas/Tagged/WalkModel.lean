import Shared.WalkVec
import TDFA.Stack

open Aeneas Aeneas.Std GateStudy.WalkVec GateStudy.TDFA.Ordered
namespace GateStudy.WalkModel

variable {I T : Type}

abbrev Todo (I T : Type) := List (I × List T)
abbrev Answer (I T : Type) := Frontier I (List T)

def decode (s : Stack I T) : Todo I T := (contents s).map fun (q,v) => (q,v.val)

def Encodes (o : walk.Output I T) (p : List I) (t : List T) (f : Answer I T) : Prop :=
  o.pending.val = p ++ f.pending.map Prod.fst ∧
  o.saved = f.saved.isSome ∧
  o.transfer.val = t ++ f.pending.flatMap Prod.snd ++ f.saved.getD []

theorem written {v : Vec T} {slot : Usize} {u : T} {back : T → Vec T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T)
      v slot = .ok (u,back)) (b : T) :
    (back b).val = v.val.set slot.val b := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨x,f⟩,read,eq⟩ := Loops.bind_inv h
  change Slice.index_mut_usize v.slice slot = .ok (x,f) at read
  obtain ⟨y,_,setter⟩ := Loops.bind_inv read
  simp at setter eq
  obtain ⟨_,rfl⟩ := setter
  change Result.ok (x,fun a => (⟨v.slice.set slot a⟩ : Vec T)) = Result.ok (u,back) at eq
  simp at eq
  obtain ⟨_,rfl⟩ := eq
  simp [alloc.vec.Vec.val]

variable [DecidableEq I] (code : I → walk.Action I) (b : T)

def run (free seen : List I) (saved : Option (List T)) (xs : Todo I T) : Answer I T :=
  match xs with
  | [] => ⟨[],saved⟩
  | (q,t)::rest =>
    if _h : q ∈ free then
      let left := free.erase q
      match code q with
      | .Skip => run left seen saved rest
      | .Accept => ⟨[],some t⟩
      | .Jump i => run left seen saved ((i,t)::rest)
      | .Write i j => run left seen saved ((i,t.set j.val b)::rest)
      | .Split i j => run left seen saved ((i,t)::(j,t)::rest)
      | .Union alts => run left seen saved (alts.val.map (fun i => (i,t)) ++ rest)
      | .Consume i =>
        if i ∈ seen then run left seen saved rest
        else
          let f := run left (i::seen) saved rest
          ⟨(i,t)::f.pending,f.saved⟩
    else run free seen saved rest
termination_by (free.length,xs.length)
decreasing_by
  all_goals
    first
    | apply Prod.Lex.left; rw [List.length_erase_of_mem _h]; have := List.length_pos_of_mem _h; omega
    | apply Prod.Lex.right; simp


def step (act : walk.Action I) (left seen : List I) (saved : Option (List T))
    (t : List T) (rest : Todo I T) : Answer I T :=
  match act with
  | .Skip => run code b left seen saved rest
  | .Accept => ⟨[],some t⟩
  | .Jump i => run code b left seen saved ((i,t)::rest)
  | .Write i j => run code b left seen saved ((i,t.set j.val b)::rest)
  | .Split i j => run code b left seen saved ((i,t)::(j,t)::rest)
  | .Union alts => run code b left seen saved (alts.val.map (fun i => (i,t)) ++ rest)
  | .Consume i =>
    if i ∈ seen then run code b left seen saved rest
    else
      let f := run code b left (i::seen) saved rest
      ⟨(i,t)::f.pending,f.saved⟩

theorem cons (free seen : List I) (saved : Option (List T))
    (q : I) (t : List T) (rest : Todo I T) :
    run code b free seen saved ((q,t)::rest) =
    step code b (if q ∈ free then code q else .Skip) (free.erase q) seen saved t rest := by
  rw [run]
  by_cases mem : q ∈ free
  · simp only [mem,↓reduceDIte,↓reduceIte]; cases code q <;> rfl
  · simp [mem,List.erase_of_not_mem mem,step]

end GateStudy.WalkModel
