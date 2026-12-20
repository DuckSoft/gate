import Frontend.HostProof
import Frontend.MarkProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.Spec.Routing
open GateStudy.AllocationProof GateStudy.EmissionProof GateStudy.HostProof
open GateStudy.NumberedProof (Body anyByte)
open GateStudy.BitProof GateStudy.OwnerProof GateStudy.ActivityProof
namespace GateStudy.TerminalProof

variable {g h t : Adj} {xs ys : Index} {v : Usize}
    {n : Nat} {rules : Rules n} {row : Fin n → priority.Predicate}
    {ids : List (Fin n)} {slot : Fin n → Usize}

def Loop (g : Adj) (v : Usize) := ArcAt g.slice v v anyByte

private theorem regular {body : Body} (built : Built g xs)
    (mem : (v.val,body) ∈ xs) : Loop g v := by
  obtain ⟨_,_,view,done⟩ := built
  have layout := AllocationProof.layout view done mem
  obtain ⟨a,b,ha,hb,arc⟩ := layout.emitted (v.val,anyByte,v.val)
    (by simp [EdgeProof.predicate,TDFA.Wiring.predicate,anyByte])
  have ea : v = a := UScalar.eq_of_val_eq ha
  have eb : v = b := UScalar.eq_of_val_eq hb
  subst a b
  exact arc

private theorem main {m} (call : MainCall g m v h) (prev : Built g xs) :
    ∃ zs, Extension g xs h zs ∧ ∀ t ys, Extension h zs t ys → Loop t v := by
  cases call with
  | exact more literal | segment more literal =>
    have first := more.extend prev
    obtain ⟨next,recognize⟩ := literal.grow first.done
    refine ⟨_,first.follow next,?_⟩
    intro t ys later
    obtain ⟨endpt⟩ := recognize _ later.graph
    exact (endpt.arcs _ _).mpr (.inl ⟨rfl,rfl⟩)
  | pattern pred _ _ | direct pred _ =>
    exact ⟨_,pred.grow prev,fun _ _ later =>
      regular later.done (later.retained _ List.mem_cons_self)⟩

private theorem excludeAll {ks vs} (calls : Exclusions g ks vs h) (prev : Built g xs) :
    ∃ zs, Extension g xs h zs ∧ ∀ t ys, Extension h zs t ys → ∀ v ∈ vs, Loop t v := by
  induction calls generalizing xs with
  | nil => exact ⟨_,.refl prev,by simp⟩
  | cons pred _ _ _ ih =>
    have first := pred.grow prev
    obtain ⟨_,rest,tail⟩ := ih first.done
    refine ⟨_,first.follow rest,?_⟩
    intro t ys later v mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact regular later.done ((rest.follow later).retained _ List.mem_cons_self)
    exact tail _ _ later _ old

theorem rows (calls : Compile rules row g ids h) (prev : Built g xs) :
    ∃ zs, Extension g xs h zs ∧
      ∀ i ∈ ids, ∀ v ∈ (row i).accept :: (row i).exclusions.val, Loop h v := by
  induction calls generalizing xs with
  | nil => exact ⟨_,.refl prev,by simp⟩
  | cons one rest _ ih =>
    obtain ⟨_,a,acc⟩ := main one prev
    obtain ⟨_,b,exc⟩ := excludeAll rest a.done
    obtain ⟨_,c,tail⟩ := ih b.done
    refine ⟨_,a.follow (b.follow c),?_⟩
    intro i hi v hv
    rcases List.mem_cons.mp hi with rfl | old
    · rcases List.mem_cons.mp hv with rfl | member
      · exact acc _ _ (b.follow c)
      exact exc _ _ c _ member
    exact tail i old v hv

private theorem member {o : Owners} {k : Kind}
    (labels : MarkProof.Rows slot row ids o)
    (flag : (belongs o v).map Prod.snd = some k.part) :
    ∃ i ∈ ids, v ∈ (row i).accept :: (row i).exclusions.val := by
  unfold belongs at flag
  obtain ⟨⟨rank,part⟩,get,eq⟩ := Option.map_eq_some_iff.mp flag
  change part = k.part at eq
  subst part
  have atNode : o.val[v.val]? = some (some (rank,k.part)) := by
    cases obs : o.val[v.val]? <;> simp [obs] at get ⊢
    exact get
  obtain ⟨i,hi,whereAt⟩ := List.mem_flatMap.mp ((recorded labels.build v rank k).mp atNode)
  refine ⟨i,hi,?_⟩
  rcases List.mem_cons.mp whereAt with h | m
  · exact List.mem_cons.mpr (.inl (congrArg Write.node h))
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp m
  have same : x = v := congrArg Write.node eq
  exact List.mem_cons_of_mem _ (same ▸ hx)

/-- The accept and exclusion flags only appear on the endpoints of
    compiled predicates and literals. Every one has a full byte loop. -/
theorem terminal {o : Owners} {s : alloc.vec.Vec ClosureProof.Arc}
    (one : g.val = [s]) (loop : s.val = [(anyByte,0#usize)])
    (calls : Compile rules row g ids h) (labels : MarkProof.Rows slot row ids o)
    (q : Usize) (endpt : (view o).accept q ∨ (view o).marker q) : Loop h q := by
  obtain ⟨_,_,each⟩ := rows calls (root one loop)
  rcases endpt with a | b
  · obtain ⟨i,hi,hq⟩ := member (k := .accept) labels a
    exact each i hi _ hq
  · obtain ⟨i,hi,hq⟩ := member (k := .marker) labels b
    exact each i hi _ hq

#print axioms rows
#print axioms terminal
end GateStudy.TerminalProof
