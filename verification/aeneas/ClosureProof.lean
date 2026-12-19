import Closure
import Loops

open Aeneas Aeneas.Std GateStudy.Loops
namespace GateStudy.ClosureProof

abbrev Queue := alloc.vec.Vec Usize
abbrev Marks := Slice U32
abbrev Arc := closure.Edge × Usize
abbrev Graph := Slice (alloc.vec.Vec Arc)

structure Valid (e : U32) (s : Marks) (q : Queue) : Prop where
  marked : ∀ x : Usize, s.val[x.val]? = some e ↔ x ∈ q.val
  unique : q.val.Nodup
  bounded : ∀ v ∈ s.val, v.val ≤ e.val

structure Adds (e : U32) (q : Queue) (xs : List Usize) (s : Marks) (r : Queue) : Prop where
  final : Valid e s r
  stable : q.val <+: r.val
  members : ∀ x, x ∈ r.val ↔ x ∈ q.val ∨ x ∈ xs

variable {e : U32} {s t : Marks} {q r : Queue}

private theorem unchanged (ok : Valid e s q) : Adds e q [] s q :=
  ⟨ok,List.prefix_refl _,by simp⟩

private theorem join {m : Queue} {u : Marks} {xs ys : List Usize}
    (a : Adds e q xs u m) (b : Adds e m ys t r) : Adds e q (xs ++ ys) t r := by
  refine ⟨b.final,a.stable.trans b.stable,?_⟩
  intro x
  rw [b.members,a.members,List.mem_append,or_assoc]

private theorem push {x : Usize} (h : q.push x = .ok r) : r.val = q.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h <;> simp at h
  subst r
  simp

private theorem enqueue (ok : Valid e s q) (x : Usize)
    (run : closure.enqueue s e q x = .ok (t,r)) : Adds e q [x] t r := by
  unfold closure.enqueue at run
  obtain ⟨v,read,h⟩ := bind_inv run
  have at_x := read_inv read
  have lt := (List.getElem?_eq_some_iff.mp at_x).choose
  split at h
  · rename_i ne
    obtain ⟨s',write,h⟩ := bind_inv h
    obtain ⟨r',app,done⟩ := bind_inv h
    simp at done
    obtain ⟨rfl,rfl⟩ := done
    have update : s'.val = s.val.set x.val e := by
      simp [Slice.update,at_x] at write
      subst s'
      simp
    have fresh : x ∉ q.val := by
      rw [← ok.marked,at_x]
      simp at ne ⊢
      scalar_tac
    have ext := push app
    refine ⟨⟨?_,?_,?_⟩,by rw [ext]; exact List.prefix_append _ _,by simp [ext]⟩
    · intro y
      rw [update,List.getElem?_set,ext]
      by_cases eq : x.val = y.val
      · have same := UScalar.eq_of_val_eq eq
        subst y
        simp [lt]
      · have diff : y ≠ x := fun h => eq (by rw [h])
        simp [eq,ok.marked,diff]
    · rw [ext,List.nodup_append]
      refine ⟨ok.unique, by simp, ?_⟩
      intro a ha b hb eq
      obtain rfl := List.mem_singleton.mp hb
      exact fresh (eq ▸ ha)
    · intro v mem
      rw [update] at mem
      rcases List.mem_or_eq_of_mem_set mem with prev|rfl
      · exact ok.bounded v prev
      · exact le_rfl
  · rename_i same
    simp at h same
    obtain ⟨rfl,rfl⟩ := h
    have mem := (ok.marked x).mp (by rw [at_x]; congr 1; scalar_tac)
    refine ⟨ok,List.prefix_refl _,?_⟩
    simp; grind

private theorem seeds (ok : Valid e s q) (items : Slice Usize)
    (j : Usize) (xs : List Usize) (tail : items.val.drop j.val = xs)
    (run : closure.closure_loop0 s e items q j = .ok (t,r)) : Adds e q xs t r := by
  induction xs generalizing q s j with
  | nil =>
    have stop : ¬ j < items.len := by simpa using tail
    rw [closure.closure_loop0.eq_def] at run
    simp [stop] at run
    obtain ⟨rfl,rfl⟩ := run
    exact unchanged ok
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [closure.closure_loop0.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨⟨u,m⟩,app,go⟩ := bind_inv run
    have a := enqueue ok x app
    exact join a (ih a.final k rest go)

def enabled (start stop : Bool) : closure.Edge → Bool
  | .Always => true
  | .Start => start
  | .End => stop
  | .Bytes _ => false

def children (start stop : Bool) (arcs : List Arc) : List Usize :=
  (arcs.filter (fun a => enabled start stop a.1)).map Prod.snd

private theorem expand (ok : Valid e s q) (row : Slice Arc) (start stop : Bool)
    (j : Usize) (xs : List Arc) (tail : row.val.drop j.val = xs)
    (run : closure.expand_loop row start stop s e q j = .ok (t,r)) :
    Adds e q (children start stop xs) t r := by
  induction xs generalizing q s j with
  | nil =>
    have done : ¬ j < row.len := by simpa using tail
    rw [closure.expand_loop.eq_def] at run
    simp [done] at run
    obtain ⟨rfl,rfl⟩ := run
    exact unchanged ok
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [closure.expand_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨flag,check,next⟩ := bind_inv run
    have bit : enabled start stop x.1 = flag := by
      cases x with
      | mk edge node => cases edge <;> simpa [enabled] using check
    obtain ⟨⟨u,m⟩,app,go⟩ := bind_inv next
    cases flag with
    | false =>
      simp at app
      obtain ⟨rfl,rfl⟩ := app
      simpa [children,bit] using ih ok k rest go
    | true =>
      have a := enqueue ok x.2 app
      simpa [children,bit] using join a (ih a.final k rest go)

def Step (g : Graph) (a b : Bool) (u v : Usize) : Prop :=
  ∃ row, g.val[u.val]? = some row ∧ v ∈ children a b row.val

inductive Reach (g : Graph) (a b : Bool) (xs : List Usize) : Usize → Prop
  | seed {u} : u ∈ xs → Reach g a b xs u
  | step {u v} : Reach g a b xs u → Step g a b u v → Reach g a b xs v

variable {g : Graph} {a b : Bool} {xs : List Usize}

/-- All seeds are present, every queued node is reachable, and every
    enabled edge from the processed prefix leads back into the queue. -/
structure Pending (g : Graph) (a b : Bool) (xs : List Usize) (q : Queue) (i : Nat) : Prop where
  seeds : xs ⊆ q.val
  sound : ∀ u ∈ q.val, Reach g a b xs u
  closed : ∀ j < i, ∀ u, q.val[j]? = some u → ∀ v, Step g a b u v → v ∈ q.val

private theorem advanceQueue {i : Nat} {x : Usize} {row : alloc.vec.Vec Arc}
    (p : Pending g a b xs q i) (cell : q.val[i]? = some x)
    (at_x : g.val[x.val]? = some row)
    (added : Adds e q (children a b row.val) t r) : Pending g a b xs r (i+1) := by
  refine ⟨fun _ h => added.stable.subset (p.seeds h),?_,?_⟩
  · intro v hv
    rcases (added.members v).mp hv with old|new
    · exact p.sound v old
    exact .step (p.sound x (List.mem_of_getElem? cell)) ⟨row,at_x,new⟩
  · intro j hj u hu v step
    have bound := (List.getElem?_eq_some_iff.mp cell).choose
    obtain ⟨tail,heq⟩ := added.stable
    rw [← heq,List.getElem?_append_left (by omega)] at hu
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact (added.members v).mpr (.inl (p.closed j lt u hu v step))
    obtain rfl := Option.some.inj (cell.symm.trans hu)
    obtain ⟨other,at_u,child⟩ := step
    obtain rfl := Option.some.inj (at_x.symm.trans at_u)
    exact (added.members v).mpr (.inr child)

private theorem loop {s : Marks} {q : Queue} (i : Usize) (ok : Valid e s q) (p : Pending g a b xs q i.val)
    (run : closure.closure_loop1 g s e a b q i = .ok (r,t)) :
    Valid e t r ∧ ∀ v, v ∈ r.val ↔ Reach g a b xs v := by
  rw [closure.closure_loop1.eq_def] at run
  dsimp only at run
  split at run
  · obtain ⟨x,read,h⟩ := bind_inv run
    rw [alloc.vec.Vec.index_slice_index] at read
    have cell : q.val[i.val]? = some x := by
      unfold alloc.vec.Vec.index_usize at read
      cases hx : q.val[i.val]? <;> simp [hx] at read
      simp [read]
    obtain ⟨row,at_x,h⟩ := bind_inv h
    obtain ⟨⟨u,m⟩,app,h⟩ := bind_inv h
    obtain ⟨k,inc,go⟩ := bind_inv h
    have add := expand ok row.deref a b 0#usize row.val (by simp [alloc.vec.Vec.deref, Slice.from_val]) app
    have more := advanceQueue p cell (read_inv at_x) add
    have next := next_inv inc
    exact loop k add.final (by rw [next]; exact more) go
  · rename_i stop
    simp at run stop
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨ok,fun v => ⟨p.sound v,?_⟩⟩
    intro h
    induction h with
    | seed h => exact p.seeds h
    | step _ step ih =>
      obtain ⟨j,lt,eq⟩ := List.mem_iff_getElem.mp ih
      exact p.closed j (by omega) _ (List.getElem?_eq_getElem lt |>.trans (congrArg some eq)) _ step
termination_by Usize.max - i.val
decreasing_by scalar_tac

/-- Partial correctness for every graph, seed slice and anchor context.
    The caller supplies a fresh epoch and the extracted Rust return value. -/
theorem closure_correct (items : Slice Usize) (fresh : ∀ v ∈ s.val, v.val < e.val)
    (run : closure.closure g s e items a b = .ok (r,t)) :
    Valid e t r ∧ ∀ v, v ∈ r.val ↔ Reach g a b items.val v := by
  unfold closure.closure at run
  obtain ⟨⟨u,m⟩,init,go⟩ := bind_inv run
  have empty : Valid e s (alloc.vec.Vec.new Usize) :=
    ⟨fun x => by
      have absent : s.val[x.val]? ≠ some e := fun equal =>
        Nat.lt_irrefl _ (fresh e (List.mem_of_getElem? equal))
      simp [absent],by simp,fun v mem => (fresh v mem).le⟩
  have add := seeds empty items 0#usize items.val (by simp) init
  refine loop 0#usize add.final ⟨?_,?_,?_⟩ go
  · intro x h
    exact (add.members x).mpr (.inr h)
  · intro x h
    exact .seed (by simpa using (add.members x).mp h)
  · simp

#print axioms closure_correct

def accepts (bit : U128) : closure.Edge → Bool
  | .Bytes mask => (mask.val &&& bit.val) != 0
  | _ => false

def hits (bit : U128) (row : List Arc) : List Usize :=
  (row.filter (fun a => accepts bit a.1)).map Prod.snd

private theorem consume (row : Slice Arc) (bit : U128)
    (j : Usize) (xs : List Arc) (tail : row.val.drop j.val = xs)
    (run : closure.consume_loop row bit q j = .ok r) :
    r.val = q.val ++ hits bit xs := by
  induction xs generalizing q j with
  | nil =>
    have done : ¬ j < row.len := by simpa using tail
    rw [closure.consume_loop.eq_def] at run
    simp [done] at run
    subst r
    simp [hits]
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [closure.consume_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨m,app,go⟩ := bind_inv run
    rw [ih k rest go]
    rcases x with ⟨edge,node⟩
    cases edge <;> simp [hits,accepts] at app ⊢
    · rw [app]
    · rw [app]
    · rw [app]
    · rename_i mask
      simp [closure.accepts_byte,lift] at app
      split at app
      · rename_i zero
        simp at app
        simp [app,zero]
      · rename_i nz
        simp [push app,nz]

def ByteEdge (g : Graph) (bit : U128) (u v : Usize) : Prop :=
  ∃ row, g.val[u.val]? = some row ∧ v ∈ hits bit row.val

private theorem targets (active : Slice Usize) (bit : U128)
    (j : Usize) (us : List Usize) (tail : active.val.drop j.val = us)
    (run : closure.targets_loop g active bit q j = .ok r) :
    ∀ v, v ∈ r.val ↔ v ∈ q.val ∨ ∃ u ∈ us, ByteEdge g bit u v := by
  induction us generalizing q j with
  | nil =>
    have done : ¬ j < active.len := by simpa using tail
    rw [closure.targets_loop.eq_def] at run
    simp [done] at run
    subst r
    simp
  | cons u us ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [closure.targets_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨row,read,h⟩ := bind_inv run
    obtain ⟨m,app,go⟩ := bind_inv h
    have dst := consume row.deref bit 0#usize row.val (by simp [alloc.vec.Vec.deref]) app
    intro v
    rw [ih k rest go v,dst,List.mem_append,or_assoc]
    simp [ByteEdge,read_inv read,or_and_right,exists_or]

/-- A byte transition consumes exactly one matching edge and then any
    number of unconditional edges. Anchor tests wait for the caller. -/
def Transition (g : Graph) (bit : U128) (us : List Usize) (v : Usize) : Prop :=
  ∃ u ∈ us, ∃ w, ByteEdge g bit u w ∧ Reach g false false [w] v

private theorem extendReach {ys : List Usize} {v : Usize}
    (incl : xs ⊆ ys) (h : Reach g a b xs v) : Reach g a b ys v := by
  induction h with
  | seed h => exact .seed (incl h)
  | step _ edge ih => exact .step ih edge

theorem transition_correct (active : Slice Usize) (bit : U128) (dst : Queue)
    (fresh : ∀ v ∈ s.val, v.val < e.val)
    (scan : closure.targets g active bit = .ok dst)
    (run : closure.closure g s e dst.deref false false = .ok (r,t)) :
    Valid e t r ∧ ∀ v, v ∈ r.val ↔ Transition g bit active.val v := by
  have found := targets active bit 0#usize active.val (by simp) scan
  simp at found
  obtain ⟨ok,eq⟩ := closure_correct _ fresh run
  refine ⟨ok,?_⟩
  intro v
  rw [eq]
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  constructor
  · intro h
    induction h with
    | @seed w h =>
      obtain ⟨u,hu,edge⟩ := (found w).mp h
      exact ⟨u,hu,w,edge,.seed (by simp)⟩
    | step _ edge ih =>
      obtain ⟨u,hu,w,byte,reach⟩ := ih
      exact ⟨u,hu,w,byte,.step reach edge⟩
  · rintro ⟨u,hu,w,byte,reach⟩
    exact extendReach (by simpa using (found w).mpr ⟨u,hu,byte⟩) reach

#print axioms transition_correct
end GateStudy.ClosureProof
