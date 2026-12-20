import Frontend.EmissionProof
import Frontend.LiteralProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.TDFA GateStudy.TDFA.Wiring
open GateStudy.AllocationProof GateStudy.EmissionProof GateStudy.ClosureProof
open GateStudy.BitProof GateStudy.EdgeProof

namespace GateStudy.IndexProof

variable {s t u : Adj} {n k : Nat} {es more : Edges closure.Edge}
    {v a : Usize} {key : Path.Bytes}

/-- Extending the graph cannot change incoming arcs at an existing
    vertex. Outgoing branches may be added to any trie vertex. -/
structure Extends (s t : Adj) : Prop where
  grows : s.val.length ≤ t.val.length
  arcs : ∀ v : Usize, v.val < s.val.length → ∀ a e,
    ArcAt t.slice v a e ↔ ArcAt s.slice v a e

theorem Extends.trans (x : Extends s t) (y : Extends t u) : Extends s u :=
  ⟨Nat.le_trans x.grows y.grows,fun v h a e =>
    (y.arcs v (Nat.lt_of_lt_of_le h x.grows) a e).trans (x.arcs v h a e)⟩

theorem arc {g : Graph} (view : View g n es) (v a : Usize) (e : closure.Edge) :
    ArcAt g v a e ↔ (a.val,e,v.val) ∈ es := by
  rw [← view.wires]
  constructor
  · exact fun h => ⟨a,v,rfl,rfl,h⟩
  · rintro ⟨x,y,hx,hy,h⟩
    obtain rfl := UScalar.eq_of_val_eq (show a.val = x.val from hx)
    obtain rfl := UScalar.eq_of_val_eq (show v.val = y.val from hy)
    exact h

theorem preserves (init : View s.slice n es) (after : View t.slice k (es ++ more))
    (le : n ≤ k) (own : Batch.Private n k more) : Extends s t := by
  have before : s.val.length = n := init.size
  have done : t.val.length = k := after.size
  refine ⟨by omega,?_⟩
  intro i small a e
  rw [arc after,arc init,List.mem_append]
  apply or_iff_left
  intro mem
  have clash : n ≤ i.val := (own _ mem).1
  omega

theorem regular {xs : Index} {body : Thompson.Expr closure.Edge} {g : Adj}
    (prev : Built s xs) (node : Fresh s v t) (run : Emit t 0#usize v body u)
    (last : Insert u v NumberedProof.anyByte v g) : Extends s g := by
  obtain ⟨m,old,view,_⟩ := prev
  obtain ⟨eq,init⟩ := node.next view
  have wired := run.wiring init (by simp) (by omega)
  have final := insert wired last
  subst m
  exact preserves view (by simpa [Batch.chunk,List.append_assoc] using final)
    (by omega) (Batch.owned .Always NumberedProof.anyByte body v.val)

structure Added (s t : Adj) (v : Usize) (entries : Edges closure.Edge) : Prop where
  extendsGraph : Extends s t
  positive : v ≠ 0#usize
  inside : v.val < t.val.length
  arcs : ∀ a e, ArcAt t.slice v a e ↔ (a.val,e,v.val) ∈ entries

theorem trie {xs : Index} (prev : Built s xs) (node : Fresh s v u)
    (writes : Incoming v u more t) : Added s t v more := by
  obtain ⟨m,old,view,built⟩ := prev
  obtain ⟨eq,init⟩ := node.next view
  obtain ⟨final,targets⟩ := writes.append init
  have inv := Batch.separate built
  have pos := inv.positive
  have len : t.val.length = m+1 := final.size
  refine ⟨preserves view final (by omega) (fun e h => by rw [targets e h,eq]; omega),
    by scalar_tac,by omega,?_⟩
  intro a e
  rw [arc final,List.mem_append]
  apply or_iff_right
  intro mem
  rcases inv.previous _ mem with h|h
  · simp at h; omega
  · have : v.val < m := h.2
    omega

/-- A reusable trie prefix. Cache hits keep a path unchanged. A miss
    adds a single byte arc into a fresh vertex. -/
inductive Chain : Adj → Path.Bytes → Usize → Prop where
  | root {s t : Adj} {v : Usize} : Added s t v [(0,.Start,v.val)] → Chain t [] v
  | reuse {s t : Adj} {key : Path.Bytes} {v : Usize} : Chain s key v → Extends s t → Chain t key v
  | branch {s t : Adj} {key : Path.Bytes} {a v : Usize} {c : U8} {m : U128} : Chain s key a →
      closure.bit c = .ok m → Added s t v [(a.val,.Bytes m,v.val)] →
      Chain t (key ++ [UInt8.ofNat c.val]) v

theorem Chain.later (chain : Chain s key v) (after : Extends s t) :
    LiteralProof.Built t.slice key v := by
  induction chain generalizing t with
  | root add =>
    apply LiteralProof.Built.root add.positive
    intro a e
    rw [after.arcs _ add.inside,add.arcs]
    simp
    intro _; exact ⟨fun h => UScalar.eq_of_val_eq (by simp [h]),fun h => by simp [h]⟩
  | reuse _ growth ih => exact ih (growth.trans after)
  | branch _ run add ih =>
    refine .child (ih (add.extendsGraph.trans after)) add.positive _ _ run ?_
    intro a e
    rw [after.arcs _ add.inside,add.arcs]
    simp
    intro _; exact ⟨UScalar.eq_of_val_eq,fun h => by simp [h]⟩

def output (a v : Usize) (e : closure.Edge) (extra : Option closure.Edge) :
    Edges closure.Edge :=
  (v.val,NumberedProof.anyByte,v.val)::(a.val,e,v.val)::
    (extra.toList.map fun x => (a.val,x,v.val))

theorem terminal {ext e extra} (chain : Chain s key a)
    (edge : closure.literal_edges ext (decide (key.getLast? = some 47)) = .ok (e,extra))
    (add : Added s t v (output a v e extra)) (after : Extends t u) :
    Nonempty (LiteralProof.Terminal u.slice key ext v) := by
  refine ⟨⟨a,chain.later (add.extendsGraph.trans after),add.positive,e,extra,edge,?_⟩⟩
  intro src x
  rw [after.arcs _ add.inside,add.arcs]
  cases extra <;> simp [output,LiteralProof.offered,NumberedProof.anyByte] <;> grind

#print axioms GateStudy.IndexProof.regular
#print axioms GateStudy.IndexProof.trie
#print axioms GateStudy.IndexProof.terminal
end GateStudy.IndexProof
