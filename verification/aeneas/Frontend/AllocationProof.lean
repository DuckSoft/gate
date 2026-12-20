import TDFA.Batch
import Frontend.EdgeProof
import Shared.WalkVec

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.ClosureProof GateStudy.EdgeProof
open GateStudy.BitProof GateStudy.TDFA.Wiring
namespace GateStudy.AllocationProof

abbrev Adj := alloc.vec.Vec (alloc.vec.Vec Arc)

structure View (g : Graph) (n : Nat) (es : Edges closure.Edge) : Prop where
  size : g.val.length = n
  wires : ∀ e, Wired g e ↔ e ∈ es

variable {n : Nat} {es : Edges closure.Edge} {a b : Usize} {e : closure.Edge}

private theorem empty_row {g g' : Graph}
    (add : g'.val = g.val ++ [alloc.vec.Vec.new Arc]) :
    ArcAt g' b a e ↔ ArcAt g b a e := by
  unfold ArcAt
  by_cases small : a.val < g.val.length
  · simp [add,List.getElem?_append_left small]
  · have miss : g.val[a.val]? = none := List.getElem?_eq_none (by omega)
    rw [show g'.val = _ from add]
    simp only [List.getElem?_append_right (by omega : g.val.length ≤ a.val),miss]
    cases a.val - g.val.length <;> simp [alloc.vec.Vec.new]

theorem fresh {T : Type} {g g' : Adj} {os os' : alloc.vec.Vec T} {o : T}
    (init : View g.slice n es)
    (call : closure.new_node g os o = .ok (a,g',os')) :
    a.val = n ∧ View g'.slice (n+1) es ∧ os'.val = os.val ++ [o] := by
  unfold closure.new_node at call
  obtain ⟨rows,put,call⟩ := bind_inv call
  obtain ⟨tags,tag,call⟩ := bind_inv call
  simp at call
  obtain ⟨rfl,rfl,rfl⟩ := call
  have add : rows.slice.val = g.slice.val ++ [alloc.vec.Vec.new Arc] := WalkVec.push put
  refine ⟨?_,⟨by simp [add,init.size],?_⟩,WalkVec.push tag⟩
  · simpa [alloc.vec.Vec.val] using init.size
  · intro edge
    rw [← init.wires]
    simp only [Wired,empty_row add]

private theorem update {g g' : Graph}
    (call : closure.insert g a e b = .ok g') :
    ∃ row newRow, g.val[a.val]? = some row ∧
      g'.val = g.val.set a.val newRow ∧ newRow.val = row.val ++ [(e,b)] := by
  unfold closure.insert at call
  obtain ⟨⟨row,back⟩,read,call⟩ := bind_inv call
  obtain ⟨r,put,call⟩ := bind_inv call
  obtain ⟨x,get,eq⟩ := bind_inv read
  simp at eq call
  obtain ⟨rfl,rfl⟩ := eq
  subst g'
  refine ⟨x,r,?_,by simp,WalkVec.push put⟩
  simp [Slice.index_usize] at get
  split at get <;> simp_all

private theorem append_arc {g g' : Graph}
    (call : closure.insert g a e b = .ok g') (v u : Usize) (f : closure.Edge) :
    ArcAt g' v u f ↔ ArcAt g v u f ∨ (u = a ∧ f = e ∧ v = b) := by
  obtain ⟨r,r',read,wrote,added⟩ := update call
  have lt : a.val < g.val.length := List.getElem?_eq_some_iff.mp read |>.choose
  by_cases same : u.val = a.val
  · obtain rfl := UScalar.eq_of_val_eq same
    have row := (List.getElem?_eq_some_iff.mp read).choose_spec
    simp [ArcAt,wrote,lt,row,added]
  · have ne : u ≠ a := fun eq => same (congrArg UScalar.val eq)
    simp [ArcAt,wrote,Ne.symm same,ne]

theorem insert {g g' : Graph} (init : View g n es)
    (call : closure.insert g a e b = .ok g') :
    View g' n (es ++ [(a.val,e,b.val)]) := by
  obtain ⟨r,r',_,wrote,_⟩ := update call
  refine ⟨by simp [wrote,init.size],?_⟩
  rintro ⟨i,f,j⟩
  rw [List.mem_append,← init.wires]
  simp only [Wired,append_arc call,List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨u,v,rfl,rfl,h|⟨rfl,rfl,rfl⟩⟩
    · exact .inl ⟨u,v,rfl,rfl,h⟩
    · exact .inr ⟨rfl,rfl,rfl⟩
  · rintro (⟨u,v,rfl,rfl,h⟩|⟨rfl,rfl,rfl⟩)
    · exact ⟨u,v,rfl,rfl,.inl h⟩
    · exact ⟨a,b,rfl,rfl,.inr ⟨rfl,rfl,rfl⟩⟩

open GateStudy.TDFA

theorem layout {g : Graph} {xs : List (Nat × Thompson.Expr closure.Edge)}
    {body : Thompson.Expr closure.Edge}
    (init : View g n es)
    (built : Batch.Built .Always (.Bytes core.num.U128.MAX) n es xs)
    (member : (a.val,body) ∈ xs) : EdgeProof.Layout g a body (a.val+1) := by
  have localGraph := (Batch.separate built).valid _ _ member
  exact ⟨localGraph.positive,by omega,
    fun e h => (init.wires e).mpr (localGraph.included e h),
    fun e h => localGraph.excluded e ((init.wires e).mp h)⟩

#print axioms GateStudy.AllocationProof.fresh
#print axioms GateStudy.AllocationProof.insert
#print axioms GateStudy.AllocationProof.layout
end GateStudy.AllocationProof
