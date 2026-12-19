import Router.Funs
import PlainArrayProof
import WalkVec

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.PlainLayoutProof
namespace GateStudy.StateProof

variable {row : state.State} {q b x y z : Usize}

theorem read (h : row.next.index_usize b = .ok x) :
    row.next.val[b.val]? = some x := by
  unfold Aeneas.Std.Array.index_usize at h
  split at h <;> simp_all

theorem add (h : (x + y : Result Usize) = .ok z) : z.val = x.val + y.val := by
  change UScalar.add x y = Result.ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst z; simp

theorem mul (h : (x * y : Result Usize) = .ok z) : z.val = x.val * y.val := by
  change UScalar.mul x y = Result.ok z at h
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst z; simp

theorem word (h : state.encode row = .ok z) :
    z.val = encode (row.winner.map UScalar.val) := by
  unfold state.encode at h
  cases eq : row.winner with
  | none => simp [eq] at h; simp [← h,encode]
  | some id =>
    simp only [eq,lift,bind_ok] at h
    have cast : (UScalar.cast .Usize id).val = id.val := by scalar_tac
    simp [add h,cast,encode]

private theorem scan {b : Usize} (h : state.terminal_loop row q b = .ok true)
    (i : Nat) (lo : b.val ≤ i) (hi : i < 128) : row.next.val[i]? = some q := by
  rw [state.terminal_loop.eq_def] at h
  split at h
  · obtain ⟨t,hit,h⟩ := bind_inv h
    split at h
    · simp at h
    · rename_i eq
      have same : t = q := UScalar.eq_of_val_eq (by simpa using eq)
      obtain ⟨j,inc,run⟩ := bind_inv h
      have step := next_inv inc
      by_cases e : b.val = i
      · rw [← e,← same]; exact read hit
      · exact scan run i (by omega) hi
  · rename_i stop
    have le : 128 ≤ b.val := by simpa [state.ALPHABET] using stop
    omega
termination_by 128 - b.val
decreasing_by omega

theorem terminal (h : state.terminal row q = .ok true) (i : Nat) (hi : i < 128) :
    row.next.val[i]? = some q := scan h i (by simp) hi

open Classical in
noncomputable def stop (row : state.State) (q : Usize) : Bool :=
  decide (state.terminal row q = .ok true)

theorem stopped (h : stop row q = true) (i : Nat) (hi : i < 128) :
    row.next.val[i]? = some q := terminal (by simpa [stop] using h) i hi

end GateStudy.StateProof
#print axioms GateStudy.StateProof.word
#print axioms GateStudy.StateProof.stopped
