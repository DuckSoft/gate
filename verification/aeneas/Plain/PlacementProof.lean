import Tagged.DispatchProof
import Plain.PlainArrayProof

open GateStudy.NativeProof GateStudy.HandoffProof GateStudy.TDFA GateStudy.Spec
open GateStudy.DispatchProof
namespace GateStudy.PlacementProof

open PlainEmitProof in
def plain (a : Program) : Engine Instruction Unit (Option Nat) where
  entry := a.entry
  stop
    | .block _ => false
    | _ => true
  block
    | .block i => a.block i
    | t => ⟨[],t,.skip⟩
  finish l _ p := PlainEmitProof.run a l p
  update _ _ := ()

theorem plain_flat (a : PlainEmitProof.Program) (l : PlainEmitProof.Instruction) (p : Path.Bytes) :
    flat (plain a) l () p = PlainEmitProof.run a l p := by
  induction p generalizing l with
  | nil => rfl
  | cons b bs ih =>
    cases l with
    | table | done => rfl
    | block i =>
      rw [flat]
      exact ih _

theorem plain_entry (a : PlainEmitProof.Program) {s : Schedule PlainEmitProof.Instruction}
    (built : Complete (plain a) s) (p : Path.Bytes) :
    DispatchProof.run (plain a) s () p = PlainEmitProof.run a a.entry p := by
  rw [entry _ built]
  exact plain_flat a a.entry p

variable {L : Type} {code : Code L} {t : PackedProof.Table}

def tagged (a : Mixed code t) : Engine L (Bank × Nat) Output where
  entry := code.entry
  stop l := a.table l || code.terminal l
  block := a.block
  finish l state p := NativeProof.run a l state.1 state.2 p
  update cmd state := (applyCmd cmd state.1 state.2,state.2 + 1)

theorem tagged_flat (a : Mixed code t) (l : L) (s : Bank × Nat) (p : Path.Bytes) :
    flat (tagged a) l s p = NativeProof.run a l s.1 s.2 p := by
  induction p generalizing l s with
  | nil => rfl
  | cons b bs ih =>
    rw [flat]
    cases mode : a.table l <;> cases stop : code.terminal l <;>
      simp only [tagged,mode,stop,Bool.or_false,Bool.or_true,Bool.false_eq_true,↓reduceIte]
    rw [NativeProof.run]
    simp only [mode,stop,Bool.false_eq_true,↓reduceIte]
    exact ih _ _

theorem tagged_entry (a : Mixed code t) {s : Schedule L}
    (built : Complete (tagged a) s) (p : Path.Bytes) :
    DispatchProof.run (tagged a) s ((fun _ => 0),0) p =
      NativeProof.run a code.entry (fun _ => 0) 0 p := by
  rw [entry _ built]
  exact tagged_flat a code.entry _ p

#print axioms plain_entry
#print axioms tagged_entry
end GateStudy.PlacementProof
