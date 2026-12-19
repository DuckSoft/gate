import WalkMap
import WalkSets
import TDFA.Layout

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.TDFA.Ordered
open GateStudy.Spec GateStudy.WalkProof GateStudy.WalkModel GateStudy.WalkVec
namespace GateStudy.WalkClosure

variable {r : Regex.Program} {w : Nat} {slots : Fin w → Nat}
  {anchored start : Bool} {look : Option UInt8} {f : Frontier (PC r) (Sources w)}

def initial (anchored start : Bool) (f : Frontier (PC r) (Sources w)) :=
  if !f.saved.isSome && (start || !anchored) then
    f.pending ++ [(r.entry,fun _ => Source.unset)]
  else f.pending

abbrev Output (r : Regex.Program) := walk.Output (PC r) moves.Source

/-- Conditions on the adapter and the initial Rust stack, plus the actual
    successful call. No result of an abstract closure is an input. -/
structure Call (r : Regex.Program) {w : Nat} (slots : Fin w → Nat)
    (anchored start : Bool) (look : Option UInt8) (f : Frontier (PC r) (Sources w))
    (out : Output r) where
  F : Type
  G : Type
  E : Type
  ci : core.marker.Copy (PC r)
  ct : core.marker.Copy moves.Source
  pureTags : Pure ct
  code : PC r → walk.Action (PC r)
  inspect : Inspect (PC r) F E
  fresh : Fresh (PC r) G
  adapter : WalkSets.Adapter code inspect fresh
  owner : PC r → PC r
  instruction : ∀ q, owner q = q →
    WalkLink.Instruction owner (selected r slots Source.boundary start look)
      List.ofFn Source.boundary q (code q)
  roots : ∀ x ∈ initial anchored start f, owner x.1 = x.1
  xs : WalkVec.Stack (PC r) moves.Source
  saved : Option (Vec moves.Source)
  stack : (decode xs).map (thread (List.map MovesProof.decode)) =
    (initial anchored start f).map (thread List.ofFn)
  fallback : (saved.map alloc.vec.Vec.val).map (List.map MovesProof.decode) = f.saved.map List.ofFn
  visits : F
  successors : G
  emptyVisits : ∀ q, ¬ adapter.visited visits q
  emptySuccessors : ∀ q, ¬ adapter.emitted successors q
  success : walk.walk ci ct inspect fresh xs saved moves.Source.Boundary visits successors = .ok (.Ok out)

def control (o : Output r) : Control (PC r) := ⟨o.pending.val,o.saved⟩

theorem exact_output {o : Output r} (c : Call r slots anchored start look f o) :
    let result := Stack.execute r slots anchored start look f
    control o = shape result ∧ o.transfer.val.map MovesProof.decode = flatten result := by
  have aligned : WalkFan.Aligned c.owner (List.finRange r.size) (List.finRange r.size) :=
    ⟨List.nodup_finRange _,List.nodup_finRange _,fun _ _ => Iff.rfl,fun _ _ => by simp⟩
  have available : c.adapter.callbacks.available c.visits (List.finRange r.size) :=
    ⟨List.nodup_finRange _,fun q => by simp [c.emptyVisits q]⟩
  have unused : c.adapter.callbacks.used c.successors [] := fun q => by simp [c.emptySuccessors q]
  have raw := WalkProof.correct c.adapter.callbacks c.pureTags available unused c.success
  have h := WalkMap.decoded MovesProof.decode raw
  dsimp only at h
  rw [WalkMap.decode_run,c.stack,c.fallback] at h
  rw [show MovesProof.decode moves.Source.Boundary = Source.boundary from rfl] at h
  rw [WalkLink.simulate c.instruction _ _ _ aligned c.roots] at h
  let result := Stack.execute r slots anchored start look f
  have mapped : Stack.run (selected r slots Source.boundary start look)
      (List.finRange r.size) [] f.saved (initial anchored start f) = result := rfl
  rw [mapped] at h
  change control o = shape result ∧ o.transfer.val.map MovesProof.decode = flatten result
  cases eq : result with
  | mk pending saved =>
    rw [eq] at h
    cases saved <;>
      simp [Frontier.map,Function.comp_def,thread,List.flatMap_map] at h <;>
      simp [control,shape,flatten,h.1,h.2.1,h.2.2]

#print axioms GateStudy.WalkClosure.exact_output
end GateStudy.WalkClosure
