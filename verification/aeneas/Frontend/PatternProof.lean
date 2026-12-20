import TDFA.Recognize
import Frontend.TrieProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.TrieProof
open GateStudy.ClosureProof GateStudy.PruningProof GateStudy.TableProof GateStudy.SubsetProof
open GateStudy.TDFA.Recognize
namespace GateStudy.PatternProof

/-- A finite-state invariant between the unpruned host graph and one
    numbered regex program. Only the pending PCs and sticky accept bit
    matter. No positions, input suffixes or tag values occur here. -/
structure Simulation (g : Graph) (v : Usize) (r : Regex.Program) where
  related : Bool → Nodes Usize → State r → Prop
  init : related true (SubsetProof.initial g) (TDFA.Recognize.initial r)
  step : ∀ start xs s, related start xs s → ∀ b : Fin 128, Path.graphic (char b) →
    related false (image (move g (mask b)) xs) (advance start s (char b))
  eof : ∀ start xs s, related start xs s →
    (finish start true s ↔ image (eps g start true) xs v)

variable {g : Graph} {v : Usize} {r : Regex.Program}

theorem follow (sim : Simulation g v r) (p : Path128) (valid : (bytes p).all Path.graphic)
    (i : Nat) (xs : Nodes Usize) (s : State r) (h : sim.related (decide (i = 0)) xs s) :
    Answer s i (bytes p) ↔ image (eps g (decide (i = 0) && p.isEmpty) true)
      ((p.map mask).foldl (fun set bit => image (move g bit) set) xs) v := by
  induction p generalizing i s xs with
  | nil =>
    simp only [bytes,List.map_nil,List.isEmpty_nil,Bool.and_true,List.foldl_nil,end_iff]
    exact sim.eof _ _ _ h
  | cons b p ih =>
    have current : Path.graphic (char b) ∧ (bytes p).all Path.graphic := by
      simpa only [bytes,List.map_cons,List.all_cons,Bool.and_eq_true] using valid
    have later := sim.step _ _ _ h b current.1
    have result := ih current.2 (i+1) _ _ (by simp; exact later)
    rw [show bytes (b::p) = char b :: bytes p by rfl,TDFA.Recognize.next]
    simpa using result

theorem accepts (sim : Simulation g v r) (p : Path128) (valid : Path.Canonical (bytes p)) :
    (Regex.search r (bytes p)).isSome = true ↔ finalAt g p v := by
  rw [initial_iff]
  simpa [finalAt,full] using follow sim p (Path.canonical_of_success valid).2.2 0 _ _ sim.init

#print axioms accepts
end GateStudy.PatternProof
