import Tagged.MovesProof
import Loops

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.TDFA
namespace GateStudy.GraphModel
open moves.graph

abbrev Lookup (T : Type) := core.ops.function.Fn T Usize (Slice moves.Source)

abbrev Pool := Usize → List moves.Source

def expand (ops : Pool) (e : moves.graph.Edge) : TDFA.Edge :=
  ⟨e.to.val, (ops e.op).map MovesProof.decode⟩

def translate (ops : Pool) (r : moves.graph.Row) : TDFA.Row :=
  ⟨r.count.val, r.finish.winner.map UScalar.val,
    (alloc.vec.Vec.deref r.finish.values).val.map MovesProof.decode,
    (r.edges.val.map (expand ops)).toArray⟩

def machine (ops : Pool) (rows : Slice moves.graph.Row) : Machine :=
  (rows.val.map (translate ops)).toArray

def Programs {T : Type} (reader : Lookup T) (pool : T) (ops : Pool) : Prop :=
  ∀ id op, reader.call pool id = .ok op → ops id = op.val

theorem width_ok : WIDTH = .ok 94#usize := by
  simp [WIDTH, FIRST, UScalar.cast, lift]
  have large := (126#usize).bv.isLt
  change (126#usize).val < 2 ^ System.Platform.numBits at large
  simp at large
  have eq (n : Nat) (x : Usize) (same : x.val = n) :
      ((BitVec.ofNat System.Platform.numBits n)#uscalar : Usize) = x := by
    apply UScalar.eq_of_val_eq
    change (BitVec.ofNat System.Platform.numBits n).toNat = x.val
    subst n
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt x.bv.isLt
  have cast₁ : (126#System.Platform.numBits#uscalar : Usize) = 126#usize := by exact eq _ _ (by simp)
  have cast₂ : (33#System.Platform.numBits#uscalar : Usize) = 33#usize := by exact eq _ _ (by simp)
  rw [cast₁, cast₂]
  have sub : (126#usize - 33#usize : Result Usize) = .ok 93#usize := by
    change UScalar.sub _ _ = _
    unfold UScalar.sub
    simp; exact eq _ _ (by simp)
  change (Aeneas.Std.bind (126#usize - 33#usize : Result Usize) (fun i => i + 1#usize)) = _
  rw [sub, bind_ok]
  change UScalar.add _ _ = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp [show 94 < 2 ^ System.Platform.numBits by omega]

theorem array_step {a : Aeneas.Std.Array moves.graph.Edge 94#usize}
    {k : Usize} {e : moves.graph.Edge} (h : a.val[k.val]? = some e) :
    a.index_usize k = .ok e := by
  unfold Aeneas.Std.Array.index_usize
  split <;> simp_all

end GateStudy.GraphModel
