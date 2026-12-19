import Live
import Loops
open Aeneas Aeneas.Std GateStudy.Loops
namespace GateStudy.LiveProof

abbrev Queue := alloc.vec.Vec Usize
abbrev Rows := Slice Queue

def marked (s : Rows) (id q : Usize) : Prop :=
  ∃ set, s.val[q.val]? = some set ∧ set.val.getLast? = some id

def contents (s : Rows) (q : Usize) := (s.val[q.val]?.map (fun v => v.val)).getD []

def Updated (base s : Rows) (id : Usize) (hit : Usize → Prop) : Prop :=
  ∀ q, (hit q ∧ contents s q = contents base q ++ [id]) ∨
       (¬ hit q ∧ contents s q = contents base q)

structure Invariant (base s : Rows) (id : Usize) (queue : Queue) : Prop where
  mark : ∀ q, marked s id q ↔ q ∈ queue.val
  unique : queue.val.Nodup
  update : Updated base s id (· ∈ queue.val)

structure Adds (base : Rows) (id : Usize) (q : Queue) (nodes : List Usize) (s : Rows) (r : Queue) : Prop where
  final : Invariant base s id r
  stable : q.val <+: r.val
  members : ∀ x, x ∈ r.val ↔ x ∈ q.val ∨ x ∈ nodes

private theorem seen (xs : Slice Usize) (id : Usize) (b : Bool)
    (run : live.seen xs id = .ok b) : b = true ↔ xs.val.getLast? = some id := by
  unfold live.seen at run
  simp [core.slice.Slice.is_empty] at run
  split at run
  · simp_all
  · obtain ⟨i,sub,h⟩ := bind_inv run
    obtain ⟨x,read,h⟩ := bind_inv h
    have at_i := read_inv read
    have eq : i.val = xs.val.length - 1 := by
      change UScalar.sub xs.len 1#usize = .ok i at sub
      unfold UScalar.sub at sub
      split at sub <;> simp at sub
      subst i
      change (BitVec.ofNat System.Platform.numBits (xs.val.length - 1)).toNat = _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      have bound := xs.property
      simp [Usize.max,Usize.numBits] at bound
      have pos : 0 < 2 ^ System.Platform.numBits := by simp
      omega
    simp at h
    rw [List.getLast?_eq_getElem?,← eq,at_i,← h]
    simp

variable {base s t : Rows} {id x : Usize} {q r : Queue}

private theorem push (h : q.push x = .ok r) : r.val = q.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h <;> simp at h
  subst r
  simp

private theorem visit (ok : Invariant base s id q) (v w : Queue)
    (read : s.val[x.val]? = some v) (new : x ∉ q.val)
    (app : v.push id = .ok w) (ext : q.push x = .ok r) :
    Invariant base (s.set x w) id r := by
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  have eq := push ext
  constructor
  · intro y
    rw [eq,List.mem_append,List.mem_singleton,← ok.mark y]
    simp only [marked,Slice.set,Slice.setAtNat]
    by_cases same : x.val = y.val
    · obtain rfl := UScalar.eq_of_val_eq same
      simp [inside,push app]
    · have diff : y ≠ x := fun h => same (by rw [h])
      simp [same,diff]
  · rw [eq,List.nodup_append]
    exact ⟨ok.unique,by simp,fun y hy z hz e =>
      new (by obtain rfl := List.mem_singleton.mp hz; exact e ▸ hy)⟩

  · intro y
    have before := ok.update y
    simp only [eq,List.mem_append,List.mem_singleton]
    by_cases same : x = y
    · subst y
      have prior := (before.resolve_left (fun h => new h.1)).2
      left
      refine ⟨Or.inr rfl,?_⟩
      rw [← prior]
      simp only [contents,Slice.set,Slice.setAtNat,read]
      simp [inside,push app]
    · have diff : x.val ≠ y.val := fun e => same (UScalar.eq_of_val_eq e)
      simpa [contents,Slice.set,Slice.setAtNat,diff,Ne.symm same] using before

variable {B E : Type} {inst : live.Budget B E} {pred : Rows} {u z : B}

private theorem enqueue (nodes : Slice Usize) (xs : List Usize) (i : Usize)
    (tail : nodes.val.drop i.val = xs) (ok : Invariant base s id q)
    (run : live.enqueue_loop inst pred s q id nodes u i = .ok (.Ok (),t,r,z)) :
    Adds base id q xs t r := by
  induction xs generalizing i s q u with
  | nil =>
    have stop : ¬ i < nodes.len := by simpa using tail
    rw [live.enqueue_loop.eq_def] at run
    simp [stop] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    exact ⟨ok,List.prefix_refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [live.enqueue_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨v,read,h⟩ := bind_inv run
    obtain ⟨b,test,go⟩ := bind_inv h
    have at_x := read_inv read
    have flag : b = true ↔ x ∈ q.val := by
      rw [← ok.mark,marked]
      simpa [at_x,alloc.vec.Vec.deref,Slice.from_val] using seen _ _ _ test
    cases b with
    | true =>
      have mem := flag.mp rfl
      have more := ih k rest ok go
      refine ⟨more.final,more.stable,?_⟩
      intro y
      rw [more.members,List.mem_cons]
      grind
    | false =>
      have new : x ∉ q.val := fun h => Bool.false_ne_true (flag.mpr h)
      simp only [Bool.false_eq_true,ite_false] at go
      obtain ⟨row,_,go⟩ := bind_inv go
      obtain ⟨⟨out,next⟩,_,go⟩ := bind_inv go
      cases out with
      | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at go
      | Ok =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at go
        obtain ⟨⟨val,back⟩,update,go⟩ := bind_inv go
        simp [Slice.index_mut_usize,read] at update
        obtain ⟨rfl,rfl⟩ := update
        obtain ⟨w,app,go⟩ := bind_inv go
        obtain ⟨m,ext,go⟩ := bind_inv go
        have more := ih k rest (visit ok v w at_x new app ext) go
        have eq := push ext
        refine ⟨more.final,?_,?_⟩
        · apply List.IsPrefix.trans _ more.stable
          rw [eq]
          exact List.prefix_append _ _
        · intro y
          rw [more.members,eq,List.mem_append,List.mem_singleton,List.mem_cons,or_assoc]

def Step (g : Rows) (x y : Usize) : Prop :=
  ∃ row, g.val[x.val]? = some row ∧ y ∈ row.val

inductive Reach (g : Rows) (seeds : List Usize) : Usize → Prop where
  | seed {x : Usize} : x ∈ seeds → Reach g seeds x
  | step {x y : Usize} : Reach g seeds x → Step g x y → Reach g seeds y

structure Pending (g : Rows) (seeds : List Usize) (queue : Queue) (i : Nat) : Prop where
  initial : seeds ⊆ queue.val
  sound : ∀ x ∈ queue.val, Reach g seeds x
  closed : ∀ j < i, ∀ x, queue.val[j]? = some x → ∀ y, Step g x y → y ∈ queue.val

variable {seeds : List Usize}

private theorem loop {s : Rows} {q : Queue} {u : B} (i : Usize) (ok : Invariant base s id q) (p : Pending pred seeds q i.val)
    (run : live.propagate_loop inst pred s id u q i = .ok (.Ok (),t,z)) :
    Updated base t id (Reach pred seeds) := by
  rw [live.propagate_loop.eq_def] at run
  dsimp only at run
  split at run
  · obtain ⟨x,read,h⟩ := bind_inv run
    rw [alloc.vec.Vec.index_slice_index] at read
    have cell : q.val[i.val]? = some x := by
      unfold alloc.vec.Vec.index_usize at read
      cases hx : q.val[i.val]? <;> simp [hx] at read
      simp [read]
    obtain ⟨row,at_x,h⟩ := bind_inv h
    obtain ⟨⟨out,s',r,u'⟩,app,go⟩ := bind_inv h
    cases out with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at go
    | Ok =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at go
      obtain ⟨k,inc,go⟩ := bind_inv go
      have add := enqueue row.deref row.val 0#usize
        (by simp [alloc.vec.Vec.deref,Slice.from_val]) ok app
      have next := next_inv inc
      apply loop k add.final _ go
      rw [next]
      refine ⟨fun _ h => add.stable.subset (p.initial h),?_,?_⟩
      · intro y hy
        rcases (add.members y).mp hy with old|new
        · exact p.sound y old
        exact .step (p.sound x (List.mem_of_getElem? cell)) ⟨row,read_inv at_x,new⟩
      · intro j hj a ha y edge
        have bound := (List.getElem?_eq_some_iff.mp cell).choose
        obtain ⟨tail,eq⟩ := add.stable
        rw [← eq,List.getElem?_append_left (by omega)] at ha
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
        · exact add.stable.subset (p.closed j lt a ha y edge)
        obtain rfl := Option.some.inj (cell.symm.trans ha)
        obtain ⟨other,there,child⟩ := edge
        obtain rfl := Option.some.inj ((read_inv at_x).symm.trans there)
        exact (add.members y).mpr (.inr child)
  · rename_i stop
    simp at run stop
    obtain ⟨rfl,rfl⟩ := run
    have same : (fun v => v ∈ q.val) = Reach pred seeds := by
      funext v
      exact propext ⟨p.sound v,by
        intro h
        induction h with
        | seed h => exact p.initial h
        | step _ step ih =>
          obtain ⟨j,lt,eq⟩ := List.mem_iff_getElem.mp ih
          exact p.closed j (by omega) _ (List.getElem?_eq_getElem lt |>.trans (congrArg some eq)) _ step⟩
    rw [← same]
    exact ok.update
termination_by Usize.max - i.val
decreasing_by scalar_tac

theorem propagate (items : Slice Usize) (fresh : ∀ v, ¬ marked s id v)
    (run : live.propagate inst pred s id items u = .ok (.Ok (),t,z)) :
    Updated s t id (Reach pred items.val) := by
  unfold live.propagate at run
  obtain ⟨⟨out,s',q',u'⟩,app,go⟩ := bind_inv run
  cases out with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at go
  | Ok =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at go
    have empty : Invariant s s id (alloc.vec.Vec.new Usize) :=
      ⟨by simp [fresh,alloc.vec.Vec.new],by simp [alloc.vec.Vec.new], by simp [Updated,alloc.vec.Vec.new]⟩
    have add := enqueue items items.val 0#usize (by simp) empty app
    apply loop 0#usize add.final _ go
    constructor
    · intro x h
      exact (add.members x).mpr (.inr h)
    · intro x h
      exact .seed (by simpa [alloc.vec.Vec.new] using (add.members x).mp h)
    · simp

#print axioms propagate
end GateStudy.LiveProof
