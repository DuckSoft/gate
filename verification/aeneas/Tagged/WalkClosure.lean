import Tagged.WalkProgram
import Tagged.SeedProof
import Tagged.WalkSets
import TDFA.Layout
open GateStudy.SeedProof

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.TDFA.Ordered
open GateStudy.Spec GateStudy.WalkProof GateStudy.WalkModel GateStudy.WalkVec
namespace GateStudy.WalkClosure

variable {r : Regex.Program} {w : Nat} {slots : Fin w → Nat}
  {anchored start : Bool} {look : Option UInt8} {f : Frontier (PC r) (Sources w)}

abbrev Output (r : Regex.Program) := walk.Output (PC r) moves.Source

/-- Conditions on the adapter and the initial Rust stack, plus the actual
    successful call. No result of an abstract closure is an input. -/
structure Call (r : Regex.Program) {w : Nat} (slots : Fin w → Nat)
    (tracker : WalkProgram.Tracker r slots) (anchored start : Bool) (look : Option UInt8)
    (f : Frontier (PC r) (Sources w))
    (out : Output r) where
  F : Type
  G : Type
  E : Type
  ci : core.marker.Copy (PC r)

  inspect : Inspect (PC r) F E
  fresh : Fresh (PC r) G
  adapter : WalkSets.Adapter (tracker.code start look) inspect fresh
  roots : ∀ x ∈ f.pending, tracker.owner x.1 = x.1
  seed : moves.seed.Seed (PC r)
  prepared : Input r ci anchored start f seed
  visits : F
  successors : G
  emptyVisits : ∀ q, ¬ adapter.visited visits q
  emptySuccessors : ∀ q, ¬ adapter.emitted successors q
  success : walk.walk ci ⟨moves.Source.Insts.CoreCloneClone⟩ inspect fresh seed.stack
    seed.fallback moves.Source.Boundary visits successors = .ok (.Ok out)

def control (o : Output r) : Control (PC r) := ⟨o.pending.val,o.saved⟩

theorem exact_output {o : Output r} {tracker : WalkProgram.Tracker r slots}
    (c : Call r slots tracker anchored start look f o) :
    let result := Stack.execute r slots anchored start look f
    control o = shape result ∧ o.transfer.val.map MovesProof.decode = flatten result := by
  have aligned : WalkFan.Aligned tracker.owner (List.finRange r.size) (List.finRange r.size) :=
    ⟨List.nodup_finRange _,List.nodup_finRange _,fun _ _ => Iff.rfl,fun _ _ => by simp⟩
  have available : c.adapter.callbacks.available c.visits (List.finRange r.size) :=
    ⟨List.nodup_finRange _,fun q => by simp [c.emptyVisits q]⟩
  have unused : c.adapter.callbacks.used c.successors [] := fun q => by simp [c.emptySuccessors q]
  have raw := WalkProof.correct c.adapter.callbacks (fun _ => rfl) available unused c.success
  have h := WalkMap.decoded MovesProof.decode raw
  dsimp only at h
  obtain ⟨stack,fallback⟩ := c.prepared.correct
  unfold readStack at stack
  rw [WalkMap.decode_run,stack,fallback] at h
  rw [show MovesProof.decode moves.Source.Boundary = Source.boundary from rfl] at h
  have roots : ∀ x ∈ initial anchored start f, tracker.owner x.1 = x.1 := by
    unfold initial
    split
    · intro x hx
      rcases List.mem_append.mp hx with old | fresh
      · exact c.roots x old
      obtain rfl := List.mem_singleton.mp fresh
      exact tracker.entry
    · exact c.roots
  rw [WalkLink.simulate (tracker.local_step start look) _ _ _ aligned roots] at h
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
