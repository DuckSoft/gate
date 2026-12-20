import Frontend.MarkProof
import Frontend.BitProof

open Aeneas Aeneas.Std GateStudy.PruningProof GateStudy.SubsetProof
open GateStudy.ClosureProof GateStudy.BitProof
namespace GateStudy.RoleProof

variable {g : Graph} {roles : View Usize} {u v : Usize} {e : closure.Edge}

/-- The HIR for an escaped exclusion has a single entry from the
    shared root via a start assertion. Its interior uses only byte
    tests and unconditional edges, including the terminal loop. -/
inductive Entry (roles : View Usize) (u v : Usize) : closure.Edge → Prop where
  | start : u = 0#usize → Entry roles u v .Start
  | free : roles.owner u = roles.owner v → exclusion roles u → Entry roles u v .Always
  | byte {bits} : roles.owner u = roles.owner v → exclusion roles u →
      Entry roles u v (.Bytes bits)

structure Layout (g : Graph) (roles : View Usize) : Prop where
  owner : ∀ {u v e}, ArcAt g v u e →
    roles.owner u = none ∨ roles.owner u = roles.owner v
  guard : ∀ {u v e}, ArcAt g v u e → exclusion roles v → Entry roles u v e

theorem consumes (g : Graph) (bit : U128) (u v : Usize) :
    ByteEdge g bit u v ↔ ∃ e, ArcAt g v u e ∧ accepts bit e = true := by
  simp only [ByteEdge,hits,ArcAt,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨row,get,⟨e,w⟩,⟨mem,yes⟩,eq⟩
    subst v
    exact ⟨e,⟨row,get,mem⟩,yes⟩
  · rintro ⟨e,⟨row,get,mem⟩,yes⟩
    exact ⟨row,get,(e,v),⟨mem,yes⟩,rfl⟩

theorem edges (l : Layout g roles)
    (loop : ∀ u, roles.accept u ∨ roles.marker u → ArcAt g u u (.Bytes core.num.U128.MAX)) :
    Edges g roles := by
  constructor
  · intro a b u v go
    obtain ⟨_,arc,_⟩ := (step ..).mp go
    exact l.owner arc
  · intro bit u v go
    obtain ⟨_,arc,_⟩ := (consumes ..).mp go
    exact l.owner arc
  · intro bit nonzero u terminal
    apply (consumes ..).mpr
    refine ⟨_,loop u terminal,?_⟩
    have small : bit.val < 2 ^ 128 := by scalar_tac
    change ((2 ^ 128 - 1 : Nat) &&& bit.val != 0) = true
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_of_lt_two_pow small]
    simp [nonzero]
  · intro u v go ex
    obtain ⟨e,arc,yes⟩ := (step ..).mp go
    cases l.guard arc ex with
    | free same h => exact ⟨same,h⟩
    | start | byte => cases yes
  · intro bit u v go ex
    obtain ⟨e,arc,yes⟩ := (consumes ..).mp go
    cases l.guard arc ex with
    | byte same h => exact ⟨same,h⟩
    | free | start => cases yes
  · intro a u v go ex
    obtain ⟨e,arc,yes⟩ := (step ..).mp go
    cases l.guard arc ex with
    | byte => cases yes
    | free same h => exact ⟨(step ..).mpr ⟨_,arc,rfl⟩,.inl h⟩
    | start root => exact ⟨(step ..).mpr ⟨_,arc,yes⟩,.inr ⟨yes,root⟩⟩

#print axioms GateStudy.RoleProof.edges
end GateStudy.RoleProof
