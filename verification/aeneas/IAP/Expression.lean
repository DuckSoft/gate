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

def fold (op : Bool) (x : Expr) : List Expr → Expr
  | [] => x
  | y :: ys => if op then .both x (fold op y ys) else .either x (fold op y ys)

theorem resolve_list (c : Client) (op : Bool) (x : Allow) (xs : List Allow)
    {q : Expr} (h : Spec.IAP.resolve c (branch op x.named (xs.map Allow.named)) = some q) :
    ∃ a as', List.Forall₂ (fun e p => Spec.IAP.resolve c e.named = some p) (x::xs) (a::as') ∧
      q = fold op a as' := by
  induction xs generalizing x q with
  | nil => exact ⟨q, [], .cons h .nil, rfl⟩
  | cons y ys ih =>
    cases hx : Spec.IAP.resolve c x.named <;>
      cases hy : Spec.IAP.resolve c (branch op y.named (ys.map Allow.named)) <;>
      cases op <;> simp [branch, Spec.IAP.resolve, hx, hy] at h
    all_goals
      cases h
      obtain ⟨z, zs, rel, eq⟩ := ih y hy
      exact ⟨_, z :: zs, .cons hx rel, by simp [fold, eq]⟩

/-! ### Stage P1: Single-pass expression resolution -/

private theorem resolve_member {r : resolved.Client} {c : Client} (rep : ClientData r c)
    (key v : Str) {q : Expr} (h : member c (decode key) (decode v) = some q) :
    ∃ slot, resolve.find_claim writer r.fields key 0#usize = .ok (some slot) ∧
      decodeExpr (.Atom (.Member slot v)) = q := by
  simp only [member] at h
  split at h
  · rename_i found
    cases h
    have mem := List.idxOf_lt_length_iff.mp found
    rw [← rep.fields] at mem
    obtain ⟨j, done, val⟩ := find_claim_correct r.fields key mem
    rw [rep.fields] at val
    exact ⟨j, done, by simp [decodeExpr, decodeAtom, val]⟩
  · contradiction

private theorem resolve_list_correct (r : resolved.Client) (op : Bool) (cs : Slice input.Expr)
    (i : Usize) (x : Expr) (xs : List Expr)
    (size : cs.val.length = i.val + (x :: xs).length)
    (children : ∀ j (h : j < (x :: xs).length),
      ∃ e re, cs.val[i.val + j]? = some e ∧
        resolve.resolve_expr writer r e = .ok (some re) ∧ decodeExpr re = (x :: xs)[j]) :
    ∃ re, resolve.resolve_list writer r cs op i = .ok (some re) ∧
      decodeExpr re = fold op x xs := by
  induction xs generalizing i x with
  | nil =>
    have valid : i.val < cs.val.length := by simp at size; omega
    have not_ge : ¬ (i >= cs.len) := by
      intro h
      have : cs.val.length ≤ i.val := by simpa using h
      omega
    obtain ⟨j, add, step⟩ := advance valid
    have done_len : j = cs.len := by
      apply UScalar.eq_of_val_eq
      simp at size
      simp [Slice.len, step]; omega
    obtain ⟨e, re, at_i, run, dec⟩ := children 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at at_i dec
    rw [resolve.resolve_list.eq_def]
    refine ⟨re, ?_, dec⟩
    simp [not_ge, read_at at_i, run, add, done_len]
  | cons y ys ih =>
    have valid : i.val < cs.val.length := by simp at size; omega
    have not_ge : ¬ (i >= cs.len) := by
      intro h
      have : cs.val.length ≤ i.val := by simpa using h
      omega
    obtain ⟨j, add, step⟩ := advance valid
    have ne_len : j ≠ cs.len := by
      intro h
      have hv := congrArg UScalar.val h
      simp [Slice.len, step] at hv size
      omega
    obtain ⟨e, head, at_i, run, decHead⟩ := children 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at at_i decHead
    have sz' : cs.val.length = j.val + (y :: ys).length := by
      simp only [List.length_cons] at size ⊢
      omega
    have rest : ∀ k (h : k < (y :: ys).length),
        ∃ e' re', cs.val[j.val + k]? = some e' ∧
          resolve.resolve_expr writer r e' = .ok (some re') ∧ decodeExpr re' = (y :: ys)[k] := by
      intro k hk
      rw [show j.val + k = i.val + (k + 1) by omega]
      exact children (k + 1) (by simpa using hk)
    obtain ⟨tail, runTail, decTail⟩ := ih j y sz' rest
    rw [resolve.resolve_list.eq_def]
    cases op with
    | true =>
      refine ⟨.Both head tail, ?_, by simp [decodeExpr, fold, decHead, decTail]⟩
      simp [not_ge, read_at at_i, run, add, ne_len, runTail]
    | false =>
      refine ⟨.Either head tail, ?_, by simp [decodeExpr, fold, decHead, decTail]⟩
      simp [not_ge, read_at at_i, run, add, ne_len, runTail]

theorem resolve_expr_correct {r : resolved.Client} {c : Client} (client : ClientData r c)
    {e : input.Expr} {x : Allow} (rep : Encodes e x)
    {q : Expr} (resolved : Spec.IAP.resolve c x.named = some q) :
    ∃ re, resolve.resolve_expr writer r e = .ok (some re) ∧ decodeExpr re = q := by
  induction rep generalizing q with
  | group v =>
    simp only [Allow.named, Spec.IAP.resolve, ← client.group] at resolved
    cases g : r.group with
    | none => simp [g] at resolved
    | some k =>
      simp [g] at resolved
      obtain ⟨slot, found, dec⟩ := resolve_member client k v resolved
      rw [resolve.resolve_expr.eq_def]
      exact ⟨.Atom (.Member slot v), by simp [g, found], dec⟩
  | claim k v =>
    simp only [Allow.named, Spec.IAP.resolve] at resolved
    rw [resolve.resolve_expr.eq_def]
    by_cases sub : decode k = "sub"
    · rw [ite_eq_left sub] at resolved
      cases resolved
      exact ⟨.Atom (.Subject v), by simp [sub], by simp [decodeExpr, decodeAtom]⟩
    · rw [ite_eq_right sub] at resolved
      obtain ⟨slot, found, dec⟩ := resolve_member client k v resolved
      exact ⟨.Atom (.Member slot v), by simp [sub, found], dec⟩
  | branch op cs x xs size _ ih =>
    rw [Allow.named] at resolved
    obtain ⟨a, as', pair, rfl⟩ := resolve_list c op x xs resolved
    have len := pair.length_eq
    have children : ∀ j (h : j < (a :: as').length),
        ∃ e' re', cs.val[(0#usize).val + j]? = some e' ∧
          resolve.resolve_expr writer r e' = .ok (some re') ∧ decodeExpr re' = (a :: as')[j] := by
      intro j hj
      have hx : j < (x :: xs).length := by omega
      have hcs : j < cs.val.length := by omega
      obtain ⟨re, run, dec⟩ := ih j hx (pair.get hx hj)
      exact ⟨cs.val[j], re, by simp [List.getElem?_eq_getElem hcs], run, dec⟩
    obtain ⟨re, run, dec⟩ := resolve_list_correct r op cs 0#usize a as' (by simpa using size.trans len) children
    cases op <;> rw [resolve.resolve_expr.eq_def] <;> exact ⟨re, run, dec⟩

/-! ### Stage P2: Pure emission from resolved IR (no lookups) -/

private theorem paren_correct (p : Option Bool) (op : Bool) (ch : Char) (out : String) :
    emitter.paren writer out p op ch =
      .ok (out ++ if p.any (· != op) then String.singleton ch else "") := by
  cases p with
  | none => simp [emitter.paren, emitter.wrapped]
  | some prev =>
    by_cases eq : prev = op
    · subst prev; simp [emitter.paren, emitter.wrapped]
    · simp [emitter.paren, emitter.wrapped, eq]

theorem emit_expr_correct (re : resolved.ResolvedExpr) (p : Option Bool) (out : String) :
    emitter.expression writer out re p = .ok (out ++ Native.predicate p (decodeExpr re)) := by
  induction re generalizing p out with
  | Atom a =>
    rw [emitter.expression.eq_def]
    cases a with
    | Subject v =>
      simp [emitter.atom, literal_correct, decodeExpr, decodeAtom, Native.predicate,
        -String.append_singleton, show String.singleton ')' = ")" from rfl, String.append_assoc]
    | Member slot v =>
      simp [emitter.atom, literal_correct, decodeExpr, decodeAtom, Native.predicate,
        -String.append_singleton, show String.singleton ')' = ")" from rfl, String.append_assoc]
  | Both l r ihl ihr =>
    rw [emitter.expression.eq_def]
    simp only [paren_correct, bind_ok, ihl, ihr, out_text, decode_toStr, decodeExpr,
      Native.predicate, Native.group, String.append_assoc]
    cases p with
    | none => simp
    | some prev =>
      by_cases eq : prev = true
      · subst prev; simp
      · simp [eq, -String.append_singleton, show String.singleton '(' = "(" from rfl,
          show String.singleton ')' = ")" from rfl]
  | Either l r ihl ihr =>
    rw [emitter.expression.eq_def]
    simp only [paren_correct, bind_ok, ihl, ihr, out_text, decode_toStr, decodeExpr,
      Native.predicate, Native.group, String.append_assoc]
    cases p with
    | none => simp
    | some prev =>
      by_cases eq : prev = false
      · subst prev; simp
      · simp [eq, -String.append_singleton, show String.singleton '(' = "(" from rfl,
          show String.singleton ')' = ")" from rfl]

end GateStudy.EmitterProof
