import Frontend.EpochProof
import Frontend.PruningProof

open Aeneas Aeneas.Std
open GateStudy.ClosureProof GateStudy.PruningProof
namespace GateStudy.SubsetProof

def nodes (xs : List Usize) : Nodes Usize := fun x => x ∈ xs

def move (g : Graph) (bit : U128) (u v : Usize) : Prop :=
  ∃ w, ByteEdge g bit u w ∧ Reach g false false [w] v

def eps (g : Graph) (start stop : Bool) (u v : Usize) : Prop :=
  Reach g start stop [u] v

variable {g : Graph} {a b : Bool} {xs : List Usize} {u v : Usize}

theorem single_origin : Reach g a b xs v ↔ image (eps g a b) (nodes xs) v := by
  constructor
  · intro h
    induction h with
    | @seed w mem => exact ⟨w,mem,.seed (by simp)⟩
    | step _ edge ih =>
      obtain ⟨w,mem,prior⟩ := ih
      exact ⟨w,mem,Reach.step prior edge⟩
  · rintro ⟨w,mem,h⟩
    unfold eps at h
    induction h with
    | seed one => rw [List.mem_singleton.mp one]; exact .seed mem
    | step _ edge ih => exact .step ih edge

/-- Input and output lists can be sorted independently between calls. -/
structure CloseRun (g : Graph) (a b : Bool) (input output : Nodes Usize) where
  epoch : U32
  before : GateStudy.ClosureProof.Marks
  after : GateStudy.ClosureProof.Marks
  seeds : Slice Usize
  queue : Queue
  prepared : EpochProof.Prepared g before epoch
  read : nodes seeds.val = input
  run : closure.closure g before epoch seeds a b = .ok (queue,after)
  write : nodes queue.val = output

theorem CloseRun.exact_image {input output : Nodes Usize}
    (c : CloseRun g a b input output) : output = image (eps g a b) input := by
  refine c.write.symm.trans (Eq.trans ?_ (congrArg (image (eps g a b)) c.read))
  funext x
  exact propext (((closure_correct c.seeds c.prepared.fresh c.run).2 x).trans single_origin)

/-- The key uses one extracted test per distinct byte mask in the graph.
    Any order works as long as the same order is used for every byte. -/
def key (tests : List U128) (bit : U128) :=
  tests.map fun mask => closure.accepts_byte mask bit

def covers (g : Graph) (tests : List U128) : Prop :=
  ∀ row ∈ g.val, ∀ mask dst, (closure.Edge.Bytes mask, dst) ∈ row.val → mask ∈ tests

theorem class_move {tests : List U128} {bit rep : U128}
    (all : covers g tests) (same : key tests rep = key tests bit) :
    move g rep = move g bit := by
  have equal : ∀ row ∈ g.val, hits rep row.val = hits bit row.val := by
    intro row hrow
    unfold hits
    congr 1
    apply List.filter_congr
    rintro ⟨edge,dst⟩ h
    cases edge with
    | Bytes mask =>
      have test := List.map_inj_left.mp same mask (all row hrow mask dst h)
      simp [closure.accepts_byte,lift] at test
      apply Bool.eq_iff_iff.mpr
      simpa [accepts] using (Bool.eq_iff_iff.mp test)
    | _ => rfl
  have edge : ByteEdge g rep = ByteEdge g bit := by
    funext x y
    apply propext
    constructor
    · rintro ⟨row,cell,hit⟩
      exact ⟨row,cell,equal row (List.mem_of_getElem? cell) ▸ hit⟩
    · rintro ⟨row,cell,hit⟩
      exact ⟨row,cell,(equal row (List.mem_of_getElem? cell)).symm ▸ hit⟩
  funext x y
  simp only [move,edge]

structure Direct (g : Graph) (rep : U128) (input output : Nodes Usize) where
  epoch : U32
  before : GateStudy.ClosureProof.Marks
  after : GateStudy.ClosureProof.Marks
  active : Slice Usize
  dst : Queue
  queue : Queue
  prepared : EpochProof.Prepared g before epoch
  read : nodes active.val = input
  scan : closure.targets g active rep = .ok dst
  run : closure.closure g before epoch dst.deref false false = .ok (queue,after)
  write : nodes queue.val = output

structure MoveRun (g : Graph) (bit : U128) (input output : Nodes Usize) where
  tests : List U128
  rep : U128
  complete : covers g tests
  same : key tests rep = key tests bit
  direct : Direct g rep input output

theorem MoveRun.exact_image {bit : U128} {input output : Nodes Usize}
    (c : MoveRun g bit input output) : output = image (move g bit) input := by
  have d := c.direct
  refine d.write.symm.trans (Eq.trans ?_ (congrArg (image (move g bit)) d.read))
  funext x
  rw [← class_move c.complete c.same]
  exact propext ((transition_correct d.active c.rep d.dst d.prepared.fresh d.scan d.run).2 x)

def exclusion (view : View Usize) (u : Usize) := view.marker u ∨ view.pending u

/-- Local obligations on the Thompson builder. After the start boundary
    a byte or unconditional edge cannot enter an exclusion from outside.
    An exclusion has no end assertion, even at the empty path. -/
structure Edges (g : Graph) (view : View Usize) : Prop where
  eps_owner : ∀ a b u v, Step g a b u v → view.owner u = none ∨ view.owner u = view.owner v
  byte_owner : ∀ bit u v, ByteEdge g bit u v → view.owner u = none ∨ view.owner u = view.owner v
  stable : ∀ bit : U128, bit.val ≠ 0 → ∀ u, view.accept u ∨ view.marker u → ByteEdge g bit u u
  anchor : ∀ u v, Step g false false u v → exclusion view v →
    view.owner u = view.owner v ∧ exclusion view u
  consume : ∀ bit u v, ByteEdge g bit u v → exclusion view v →
    view.owner u = view.owner v ∧ exclusion view u
  finish : ∀ a u v, Step g a true u v → exclusion view v →
    Step g a false u v ∧ (exclusion view u ∨ (a = true ∧ u = 0#usize))

variable {view : View Usize}

private theorem owner (e : Edges g view) (h : eps g a b u v) :
    view.owner u = none ∨ view.owner u = view.owner v := by
  unfold eps at h
  induction h with
  | seed one => rw [List.mem_singleton.mp one]; exact .inr rfl
  | step _ edge ih =>
    rcases ih with free|eq
    · exact .inl free
    rw [eq]
    exact e.eps_owner _ _ _ _ edge

private theorem anchored (e : Edges g view) (h : eps g false false u v)
    (ex : exclusion view v) : view.owner u = view.owner v ∧ exclusion view u := by
  unfold eps at h
  induction h with
  | seed one => rw [List.mem_singleton.mp one] at ex ⊢; exact ⟨rfl,ex⟩
  | step _ edge ih =>
    obtain ⟨eq,prior⟩ := e.anchor _ _ edge ex
    rw [← eq]
    exact ih prior

theorem closed (e : Edges g view) (bit : U128) (nz : bit.val ≠ 0) :
    Closed view (move g bit) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro x y ⟨w,edge,h⟩
    rcases e.byte_owner bit x w edge with free|eq
    · exact .inl free
    rw [eq]
    exact owner e h
  · exact fun x hx => ⟨x,e.stable bit nz x (.inl hx),.seed (by simp)⟩
  · exact fun x hx => ⟨x,e.stable bit nz x (.inr hx),.seed (by simp)⟩
  · rintro x y ⟨w,edge,h⟩ ex
    obtain ⟨eq,prior⟩ := anchored e h ex
    rw [← eq]
    exact e.consume bit x w edge prior

def initial (g : Graph) : Nodes Usize := eps g true false 0#usize

def full (g : Graph) (bits : List U128) : Nodes Usize :=
  bits.foldl (fun set bit => image (move g bit) set) (initial g)

theorem full_append (g : Graph) (bits : List U128) (bit : U128) :
    full g (bits ++ [bit]) = image (move g bit) (full g bits) := by
  simp [full]

private theorem saturated (bits : List U128) (mem : full g bits u)
    (edge : Step g bits.isEmpty false u v) : full g bits v := by
  induction bits using List.reverseRecOn with
  | nil => exact Reach.step mem edge
  | append_singleton bits bit _ =>
    rw [full_append] at mem ⊢
    obtain ⟨q,hq,w,byte,prior⟩ := mem
    exact ⟨q,hq,w,byte,.step prior (by simpa using edge)⟩

private theorem unchanged (e : Edges g view) (bits : List U128)
    (mem : full g bits u) (h : eps g bits.isEmpty true u v)
    (ex : exclusion view v) : full g bits v := by
  unfold eps at h
  induction h with
  | seed one => rw [List.mem_singleton.mp one]; exact mem
  | step _ edge ih =>
    obtain ⟨earlier,prev⟩ := e.finish _ _ _ edge ex
    apply saturated bits _ earlier
    rcases prev with prior|⟨empty,rfl⟩
    · exact ih prior
    · simp at empty
      subst bits
      exact Reach.seed (by simp)

theorem eof (e : Edges g view) (bits : List U128) :
    End view (full g bits) (eps g bits.isEmpty true) := by
  refine ⟨fun _ _ => owner e,fun _ _ => Reach.seed (by simp),fun _ _ => Reach.seed (by simp),?_⟩
  rintro j ⟨x,⟨y,hy,path⟩,id,marker⟩
  exact ⟨x,unchanged e bits hy path (.inl marker),id,marker⟩

/-- Execution relation on the retained subset. Inputs record calls, the
    activity summaries and the actual Rust cuts, never a reference winner. -/
inductive Run (g : Graph) (view : View Usize) : List U128 → Nodes Usize → Prop where
  | start {out : Nodes Usize} (c : CloseRun g true false (nodes [0#usize]) out)
      {s : Slice pruning.Activity} {cut : Option Usize}
      (flags : Summary view out s) (picked : pruning.dominator s = .ok cut) :
      Run g view [] (prune view out s cut)
  | next {bits : List U128} {input out : Nodes Usize} (prior : Run g view bits input)
      {bit : U128} (nz : bit.val ≠ 0) (c : MoveRun g bit input out)
      {s : Slice pruning.Activity} {cut : Option Usize}
      (flags : Summary view out s) (picked : pruning.dominator s = .ok cut) :
      Run g view (bits ++ [bit]) (prune view out s cut)

theorem reachable {bits : List U128} {retained : Nodes Usize}
    (e : Edges g view) (run : Run g view bits retained) :
    Reachable view (full g bits) retained := by
  induction run with
  | @start out c s cut flags picked =>
    have eq : out = full g [] := by
      rw [c.exact_image]
      funext x
      exact propext single_origin.symm
    rw [eq] at flags ⊢
    exact .initial s _ cut flags picked
  | @next bits input out _ bit nz c s cut flags picked ih =>
    rw [full_append]
    rw [c.exact_image] at flags ⊢
    exact .next ih _ (closed e bit nz) s cut flags picked

#print axioms class_move
#print axioms reachable
#print axioms eof
#print axioms CloseRun.exact_image
end GateStudy.SubsetProof
