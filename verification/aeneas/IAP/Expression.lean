import IAP.Lookup

open Aeneas Aeneas.Std generator
open GateStudy.Loops
open GateStudy.Spec.IAP
open GateStudy.Policy (Expr)
open GateStudy.Contract (Allow)

namespace GateStudy.EmitterProof

/-- Representation at the immutable input ABI, before any name lookup or
    simplification. The head records that the Nix operator is nonempty.
    Singleton and repeated subexpressions are retained. -/
inductive Encodes : input.Expr → Allow → Prop where
  | group (v : Str) : Encodes (.Group v) (.group (decode v))
  | claim (k v : Str) : Encodes (.Claim k v) (.claim (decode k) (decode v))
  | branch (op : Bool) (cs : Slice input.Expr) (x : Allow) (xs : List Allow)
      (size : cs.val.length = (x::xs).length)
      (each : ∀ j (h : j < (x::xs).length), Encodes (cs.val.get ⟨j, by omega⟩) ((x::xs)[j])) :
      Encodes (if op then .All cs else .Any cs) (.branch op x xs)

private def fold (op : Bool) (x : Expr) : List Expr → Expr
  | [] => x
  | y :: ys => if op then .both x (fold op y ys) else .either x (fold op y ys)

private theorem resolve_list (c : Client) (op : Bool) (x : Allow) (xs : List Allow)
    {q : Expr} (h : resolve c (branch op x.named (xs.map Allow.named)) = some q) :
    ∃ a as', List.Forall₂ (fun e p => resolve c e.named = some p) (x::xs) (a::as') ∧
      q = fold op a as' := by
  induction xs generalizing x q with
  | nil => exact ⟨q, [], .cons h .nil, rfl⟩
  | cons y ys ih =>
    cases hx : resolve c x.named <;>
      cases hy : resolve c (branch op y.named (ys.map Allow.named)) <;>
      cases op <;> simp [branch, resolve, hx, hy] at h
    all_goals
      cases h
      obtain ⟨z, zs, rel, eq⟩ := ih y hy
      exact ⟨_, z :: zs, .cons hx rel, by simp [fold, eq]⟩

private def sep (op : Bool) := if op then " && " else " || "

private def series (op : Bool) (first : Bool) : List Expr → String
  | [] => ""
  | x :: xs => (if first then "" else sep op) ++ Native.predicate (some op) x ++
      series op false xs

private theorem series_emit (op : Bool) (x : Expr) (xs : List Expr) :
    series op true (x :: xs) = Native.predicate (some op) (fold op x xs) := by
  induction xs generalizing x with
  | nil => simp [series, fold]
  | cons y ys ih =>
    have tail : series op false (y :: ys) = sep op ++ Native.predicate (some op) (fold op y ys) := by
      rw [← ih y]
      simp [series, String.append_assoc]
    rw [series, tail]
    cases op <;> simp [fold, sep, Native.predicate, Native.group, String.append_assoc]

private theorem group_emit (op : Bool) (p : Option Bool) (x : Expr) (xs : List Expr)
    (more : xs ≠ []) :
    Native.group p op (series op true (x :: xs)) = Native.predicate p (fold op x xs) := by
  rw [series_emit]
  cases xs with
  | nil => contradiction
  | cons y ys => cases op <;> simp [Native.predicate, fold, Native.group]

private def Prints (r : emitter.Client) (e : input.Expr) (a : Expr) : Prop :=
  ∀ p out, emitter.expression writer out r e p = .ok (out ++ Native.predicate p a)

private theorem siblings_correct (r : emitter.Client) (op : Bool) (cs : Slice input.Expr)
    (out : String) (i : Usize) (xs : List Expr)
    (size : cs.val.length = i.val + xs.length)
    (children : ∀ j (h : j < xs.length), ∃ e, cs.val[i.val + j]? = some e ∧ Prints r e xs[j]) :
    emitter.siblings writer out r cs op i = .ok (out ++ series op (i == 0#usize) xs) := by
  induction xs generalizing i out with
  | nil =>
    rw [emitter.siblings.eq_def]
    simp [size, series]
  | cons x xs ih =>
    have valid : i.val < cs.val.length := by simp [size]
    obtain ⟨j, next, step⟩ := advance valid
    obtain ⟨e, at_i, run⟩ := children 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at at_i run
    have nz : j ≠ 0#usize := by intro he; simp [he] at step
    have sz : cs.val.length = j.val + xs.length := by simp at size; omega
    have rest : ∀ k (h : k < xs.length), ∃ t, cs.val[j.val + k]? = some t ∧ Prints r t xs[k] := by
      intro k h
      rw [show j.val + k = i.val + (k + 1) by omega]
      exact children (k+1) (by simpa using h)
    have delim : emitter.separator writer out op i =
        .ok (out ++ if i == 0#usize then "" else sep op) := by
      cases op <;> by_cases zero : i = 0#usize <;> simp [emitter.separator, sep, zero]
    rw [emitter.siblings.eq_def]
    simp [valid, delim, read_at at_i, run _ _, next, ih _ j sz rest, beq_eq_false_iff_ne.mpr nz, series,
      String.append_assoc]

private theorem branch_correct (r : emitter.Client) (op : Bool) (cs : Slice input.Expr)
    (x : Expr) (xs : List Expr) (size : cs.val.length = (x::xs).length)
    (each : ∀ j (h : j < (x::xs).length), Prints r (cs.val.get ⟨j, by omega⟩) (x::xs)[j])
    (p : Option Bool) (out : String) :
    emitter.branch writer out r cs p op = .ok (out ++ Native.predicate p (fold op x xs)) := by
  rw [emitter.branch.eq_def]
  cases xs with
  | nil =>
    have len : cs.len = 1#usize := by scalar_tac
    have h := each 0 (by simp)
    have at0 := List.getElem?_eq_getElem (show 0 < cs.val.length by simp [size])
    simp [len, massert, Slice.index_usize, at0, fold]
    exact h p out
  | cons y ys =>
    have many : 1#usize < cs.len := by simp [size]
    have ne := Ne.symm (ne_of_lt many)
    have nested : ∀ j (h : j < (x::y::ys).length),
        ∃ e, cs.val[(0#usize).val + j]? = some e ∧ Prints r e (x::y::ys)[j] := by
      intro j h
      exact ⟨_, by simp [List.getElem?_eq_getElem (show j < cs.val.length by omega)], each j h⟩
    have loop := fun (o : String) =>
      siblings_correct r op cs o 0#usize (x::y::ys) (by simpa using size) nested
    rw [← group_emit op p x (y::ys) (by simp)]
    have ok : massert ((cs.len = 1#usize) || (cs.len > 1#usize)) = .ok () := by
      simp only [massert, gt_iff_lt, many, decide_true, Bool.or_true, ↓reduceIte]
    dsimp only
    rw [ok, bind_ok, ite_eq_right ne]
    cases p with
    | none => simp [emitter.paren, emitter.wrapped, loop, Native.group]
    | some prev =>
      by_cases same : prev = op
      · subst prev; simp [emitter.paren, emitter.wrapped, loop, Native.group]
      · simp [emitter.paren, emitter.wrapped, same, loop, Native.group, String.append_assoc,
          -String.append_singleton, show String.singleton '(' = "(" from rfl,
          show String.singleton ')' = ")" from rfl]

theorem expression_correct {r : emitter.Client} {c : Client} (client : ClientData r c)
    {e : input.Expr} {x : Allow} (rep : Encodes e x)
    {q : Expr} (resolved : resolve c x.named = some q) (p : Option Bool) (out : String) :
    emitter.expression writer out r e p = .ok (out ++ Native.predicate p q) := by
  induction rep generalizing q p out with
  | group v =>
    simp only [Allow.named, resolve, ← client.group] at resolved
    cases g : r.group with
    | none => simp [g] at resolved
    | some k =>
      simp [g] at resolved
      rw [emitter.expression.eq_def]
      simpa [g, core.option.Option.unwrap] using member_correct client k v out resolved p
  | claim k v =>
    simp only [Allow.named, resolve] at resolved
    rw [emitter.expression.eq_def]
    by_cases sub : decode k = "sub"
    · rw [ite_eq_left sub] at resolved
      cases resolved
      simp [sub, literal_correct, Native.predicate, -String.append_singleton,
        show String.singleton ')' = ")" from rfl, String.append_assoc]
    · rw [ite_eq_right sub] at resolved
      simp [sub, member_correct client k v out resolved p]
  | branch op cs x xs size _ ih =>
    rw [Allow.named] at resolved
    obtain ⟨a, as', pair, rfl⟩ := resolve_list c op x xs resolved
    have len := pair.length_eq
    have each : ∀ j (h : j < (a::as').length),
        Prints r (cs.val.get ⟨j, by omega⟩) (a::as')[j] := by
      intro j h
      have hx : j < (x::xs).length := by omega
      exact ih j hx (pair.get hx h)
    have b := branch_correct r op cs a as' (size.trans len) each p out
    cases op <;> rw [emitter.expression.eq_def] <;> exact b

end GateStudy.EmitterProof
