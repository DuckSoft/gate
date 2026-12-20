import Frontend.RepresentativeProof

open Aeneas Aeneas.Std GateStudy.Loops
namespace GateStudy.RowProof

abbrev Callback (S E : Type) := core.ops.function.FnMut S Usize (core.result.Result Usize E)

variable {S E : Type} {f : Callback S E} {repr : Slice Usize} {s : S}
    {n : Usize} {xs out : Aeneas.Std.Array Usize n} {b r z : Usize}

/-- Every direct callback and its state change in increasing column
    order. A copy uses the final value of its earlier column. -/
inductive Scan (f : Callback S E) (repr : Slice Usize)
    (out : Aeneas.Std.Array Usize n) : S → Nat → Prop where
  | done {s i} : n.val ≤ i → Scan f repr out s i
  | copy {s i r} : repr.val[i]? = some r → r.val < i →
      out.val[i]? = out.val[r.val]? → Scan f repr out s (i+1) → Scan f repr out s i
  | direct {s t} {i r z : Usize} : repr.val[i.val]? = some r → i.val ≤ r.val →
      f.call_mut s i = .ok (.Ok z,t) → out.val[i.val]? = some z →
      Scan f repr out t (i.val+1) → Scan f repr out s i.val

private theorem read (h : xs.index_usize r = .ok z) : xs.val[r.val]? = some z := by
  unfold Aeneas.Std.Array.index_usize at h
  split at h <;> simp_all

private theorem set (h : xs.update b z = .ok out) :
    out.val = xs.val.set b.val z := by
  unfold Aeneas.Std.Array.update at h
  split at h <;> simp at h
  subst out
  simp

private theorem inc {j : Usize} (h : (b + 1#usize : Result Usize) = .ok j) :
    j.val = b.val + 1 := by
  change UScalar.add b 1#usize = Result.ok j at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst j
  simp

private theorem loop {s : S} {xs : Aeneas.Std.Array Usize n} {b : Usize} (run : closure.transitions_loop f repr s xs b = .ok (.Ok out)) :
    Scan f repr out s b.val ∧ ∀ i < b.val, out.val[i]? = xs.val[i]? := by
  rw [closure.transitions_loop.eq_def] at run
  split at run
  · rename_i lt
    have bound : b.val < n.val := by scalar_tac
    obtain ⟨r,rep,run⟩ := bind_inv run
    split at run
    · rename_i prior
      have earlier : r.val < b.val := by scalar_tac
      obtain ⟨v,get,run⟩ := bind_inv run
      obtain ⟨row,write,run⟩ := bind_inv run
      obtain ⟨next,plus,run⟩ := bind_inv run
      have jump := inc plus
      obtain ⟨tail,old⟩ := loop run
      rw [jump] at tail
      refine ⟨.copy (read_inv rep) earlier ?_ tail,?_⟩
      · rw [old _ (by omega),old _ (by omega),set write]
        simp [bound,Ne.symm (Nat.ne_of_lt earlier),read get]
      · intro i small
        rw [old i (by omega),set write]
        simp [Ne.symm (Nat.ne_of_lt small)]
    · rename_i fresh
      obtain ⟨⟨v|_,t⟩,call,run⟩ := bind_inv run
      all_goals simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨row,write,run⟩ := bind_inv run
      obtain ⟨next,plus,run⟩ := bind_inv run
      have jump := inc plus
      obtain ⟨tail,old⟩ := loop run
      rw [jump] at tail
      refine ⟨.direct (read_inv rep) (by scalar_tac) call ?_ tail,?_⟩
      · rw [old _ (by omega),set write]
        simp [bound]
      · intro i small
        rw [old i (by omega),set write]
        simp [Ne.symm (Nat.ne_of_lt small)]
  · simp at run
    subst out
    exact ⟨.done (by scalar_tac),by simp⟩
termination_by n.val - b.val
decreasing_by all_goals omega

theorem trace (run : closure.transitions n f repr s = .ok (.Ok out)) :
    Scan f repr out s 0 := (loop run).1

/-- The callback may intern new subsets. Its invariant needs to hold
    only along direct calls, which leave skipped columns untouched. -/
theorem Scan.cell {invariant : S → Prop} {fact : Usize → Usize → Prop}
    (step : ∀ x i z y, invariant x → f.call_mut x i = .ok (.Ok z,y) →
      invariant y ∧ fact i z)
    {i : Nat} (scan : Scan f repr out s i) (init : invariant s)
    {j : Nat} (start : i ≤ j) (stop : j < n.val) (read : repr.val[j]? = some r) :
    (r.val < j → out.val[j]? = out.val[r.val]?) ∧
    (j ≤ r.val → ∃ b z, b.val = j ∧ out.val[j]? = some z ∧ fact b z) := by
  induction scan with
  | done h => omega
  | @copy s i a rep earlier same _ ih =>
    by_cases eq : i = j
    · subst i
      rw [read] at rep
      obtain rfl := Option.some.inj rep
      exact ⟨fun _ => same,fun _ => by omega⟩
    · exact ih init (by omega)
  | @direct s t b a z rep le call written _ ih =>
    obtain ⟨next,proven⟩ := step _ _ _ _ init call
    by_cases eq : b.val = j
    · subst j
      rw [read] at rep
      obtain rfl := Option.some.inj rep
      exact ⟨fun _ => by omega,fun _ => ⟨b,z,rfl,written,proven⟩⟩
    · exact ih next (by omega)

open GateStudy.ClassesProof

structure Row (columns : Slice Usize) (next : Fin 128 → Nat) (fact : Usize → Usize → Prop) where
  State : Type
  Error : Type
  cb : Callback State Error
  initial : State
  invariant : State → Prop
  init : invariant initial
  step : ∀ x i z y, invariant x → cb.call_mut x i = .ok (.Ok z,y) →
    invariant y ∧ fact i z
  result : Aeneas.Std.Array Usize 128#usize
  call : closure.transitions 128#usize cb columns initial = .ok (.Ok result)
  values : ∀ b : Fin 128, ∃ v, result.val[b.val]? = some v ∧ v.val = next b

variable {columns : Slice Usize} {d : RepresentativeProof.Dictionary}
    {tests : List U128} {next : Fin 128 → Nat} {fact : Usize → Usize → Prop}

theorem Row.copied (row : Row columns next fact)
    (history : RepresentativeProof.History (signatures tests) columns.val d)
    (b : Fin 128) (prior : rep tests b < b) :
    next b = next (rep tests b) := by
  obtain ⟨j,read,hj⟩ := RepresentativeProof.slot history b
  have copy := ((trace row.call).cell row.step row.init (Nat.zero_le _) b.isLt read).1
    (hj.symm ▸ prior : j.val < b.val)
  obtain ⟨x,left,hx⟩ := row.values b
  obtain ⟨y,right,hy⟩ := row.values (rep tests b)
  rw [hj,left,right] at copy
  obtain rfl := Option.some.inj copy
  exact hx.symm.trans hy

theorem Row.used (row : Row columns next fact)
    (history : RepresentativeProof.History (signatures tests) columns.val d)
    (b : Fin 128) (fixedPoint : rep tests b = b) :
    ∃ i z, i.val = b.val ∧ z.val = next b ∧ fact i z := by
  obtain ⟨j,read,hj⟩ := RepresentativeProof.slot history b
  rw [fixedPoint] at hj
  obtain ⟨i,z,hi,written,ok⟩ :=
    ((trace row.call).cell row.step row.init (Nat.zero_le _) b.isLt read).2 (by omega)
  obtain ⟨x,look,hx⟩ := row.values b
  rw [look] at written
  obtain rfl := Option.some.inj written
  exact ⟨i,_,hi,hx,ok⟩

#print axioms GateStudy.RowProof.trace
#print axioms GateStudy.RowProof.Row.used
#print axioms GateStudy.RowProof.Row.copied
end GateStudy.RowProof
