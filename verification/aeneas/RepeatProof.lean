import Repetition
import TDFA.Repeat
import Loops

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.TDFA
open GateStudy.TDFA.Thompson GateStudy.TDFA.Wiring GateStudy.TDFA.Repeat
namespace GateStudy.RepeatProof

variable {B H E A : Type} {sink : repetition.Builder B H E} {expr : H}
  {eps : A} {body : Expr A} {view : B → Nat → Edges A → Prop}

/-- The cursor counts allocated vertices. The list records edges in
    insertion order before they are grouped by source. -/
structure Builder (sink : repetition.Builder B H E) (expr : H)
    (eps : A) (body : Expr A) (view : B → Nat → Edges A → Prop) : Prop where
  fresh : ∀ {s t n es c}, view s n es → sink.fresh s = .ok (.Ok c,t) →
    c.val = n ∧ view t (n+1) es
  epsilon : ∀ {s t n es a b}, view s n es → a.val < n → b.val < n →
    sink.epsilon s a b = .ok (.Ok (),t) → view t n (es ++ [(a.val,eps,b.val)])
  nested : ∀ {s t n es a b}, view s n es → a.val < n → b.val < n →
    sink.body s expr a b = .ok (.Ok (),t) →
    view t (n+count body) (es ++ edges eps body a.val b.val n)

private def remExpr (eps : A) (body : Expr A) (lo i : Nat) (hi : Option Nat) :=
  mandatory body (rest eps body (max lo i) hi) (lo-i)

private theorem before (eps : A) (body : Expr A) {lo i : Nat} (hi : Option Nat)
    (lt : i < lo) :
    remExpr eps body lo i hi = .concat body (remExpr eps body lo (i+1) hi) := by
  unfold remExpr
  rw [max_eq_left (by omega : i ≤ lo),max_eq_left (by omega : i+1 ≤ lo),
    show lo-i = lo-(i+1)+1 by omega,mandatory]

private theorem after (eps : A) (body : Expr A) {lo i hi : Nat}
    (le : lo ≤ i) (lt : i < hi) :
    remExpr eps body lo i (some hi) =
      .orElse (.atom eps) (.concat body (remExpr eps body lo (i+1) (some hi))) := by
  unfold remExpr
  rw [max_eq_right le,max_eq_right (by omega : lo ≤ i+1),Nat.sub_eq_zero_of_le le,
      Nat.sub_eq_zero_of_le (by omega : lo ≤ i+1)]
  simp only [mandatory,rest]
  rw [show hi-i = hi-(i+1)+1 by omega,Repeat.optional]

private theorem inc {i j : U32}
    (h : (i + 1#u32 : Result U32) = .ok j) : j.val = i.val + 1 := by
  change UScalar.add i 1#u32 = Result.ok j at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split at h <;> simp at h
  subst j
  simp

set_option maxHeartbeats 3000000
local macro "call_ok " v:ident s:ident h:ident " in " r:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨$v|_, $s⟩,$h,$r⟩ := bind_inv $r
    all_goals simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $r:ident
  ))

private theorem loop (api : Builder sink expr eps body view)
    {s t : B} {a b : Usize} {lo i copies : U32} {hi : Option U32}
    {n : Nat} {es : Edges A}
    (bound : copies = hi.getD lo) (valid : lo.val ≤ copies.val)
    (pos : i.val ≤ copies.val) (init : view s n es) (ha : a.val < n) (hb : b.val < n)
    (run : repetition.repeat_loop sink s expr a b lo hi i copies = .ok (.Ok (),t)) :
    let e := remExpr eps body lo.val i.val (hi.map UScalar.val)
    view t (n+count e) (es ++ edges eps e a.val b.val n) := by
  dsimp only
  rw [repetition.repeat_loop.eq_def] at run
  split at run
  · rename_i lt
    have small : i.val < copies.val := by scalar_tac
    split at run
    · rename_i le
      have ge : lo.val ≤ i.val := by scalar_tac
      call_ok u s1 e1 in run
      call_ok c s2 e2 in run
      call_ok v s3 e3 in run
      obtain ⟨j,hj,run⟩ := bind_inv run
      have next := inc hj
      have v1 := api.epsilon init ha hb e1
      obtain ⟨hc,v2⟩ := api.fresh v1 e2
      have v3 := api.nested v2 (by omega) (by omega) e3
      have ih := loop api bound valid (by omega) v3 (by omega) (by omega) run
      cases hi with
      | none => simp at bound; subst copies; omega
      | some m =>
        simp at bound
        subst copies
        simp only [Option.map,after eps body ge small,count,edges,Nat.add_zero,
          next,hc,List.append_assoc,List.singleton_append] at ih ⊢
        simp only [Nat.add_assoc,Nat.zero_add,List.cons_append] at ih ⊢; exact ih
    · rename_i ltMin
      have less : i.val < lo.val := by scalar_tac
      call_ok c s1 e1 in run
      call_ok v s2 e2 in run
      obtain ⟨j,hj,run⟩ := bind_inv run
      have next := inc hj
      obtain ⟨hc,v1⟩ := api.fresh init e1
      have v2 := api.nested v1 (by omega) (by omega) e2
      have ih := loop api bound valid (by omega) v2 (by omega) (by omega) run
      rw [before _ _ _ less]
      simp only [count,edges,next,hc,List.append_assoc] at ih ⊢
      simp only [Nat.add_assoc] at ih ⊢; exact ih
  · rename_i done
    have eq : i = copies := by scalar_tac
    subst i copies
    cases hi with
    | some m =>
      simp [core.option.Option.is_none] at run
      simp at valid
      simpa [remExpr,rest,max_eq_right valid,Nat.sub_eq_zero_of_le valid,
        mandatory,Repeat.optional,count,edges] using api.epsilon init ha hb run
    | none =>
      simp [core.option.Option.is_none] at run
      call_ok c s1 e1 in run
      call_ok u s2 e2 in run
      call_ok d s3 e3 in run
      call_ok v s4 e4 in run
      call_ok w s5 e5 in run
      obtain ⟨hc,v1⟩ := api.fresh init e1
      have v2 := api.epsilon v1 (by omega) (by omega) e2
      obtain ⟨hd,v3⟩ := api.fresh v2 e3
      have v4 := api.nested v3 (by omega) (by omega) e4
      have v5 := api.epsilon v4 (by omega) (by omega) e5
      have v6 := api.epsilon v5 (by omega) (by omega) run
      simp [remExpr,rest,mandatory,count,edges,hc,hd,List.append_assoc] at v6 ⊢
      simpa only [← Nat.add_assoc, Nat.reduceAdd] using v6
termination_by copies.val - i.val
decreasing_by all_goals omega

theorem emitted (api : Builder sink expr eps body view)
    {s t : B} {a b : Usize} {lo : U32} {hi : Option U32}
    {n : Nat} {es : Edges A}
    (valid : lo.val ≤ (hi.getD lo).val)
    (init : view s n es) (ha : a.val < n) (hb : b.val < n)
    (run : repetition.«repeat» sink s expr a b lo hi = .ok (.Ok (),t)) :
    let e := lower eps body lo.val (hi.map UScalar.val)
    view t (n+count e) (es ++ edges eps e a.val b.val n) := by
  have go : repetition.repeat_loop sink s expr a b lo hi 0#u32 (hi.getD lo) =
      .ok (.Ok (),t) := by
    cases hi <;> simpa [repetition.«repeat»] using run
  simpa [remExpr,lower] using loop api rfl valid (by simp) init ha hb go

/-- Each successful execution appends a fragment that can be replaced
    by the counted relation even in a larger graph avoiding its nodes. -/
theorem correct (api : Builder sink expr eps body view)
    {s t : B} {a b : Usize} {lo : U32} {hi : Option U32}
    {n : Nat} {es : Edges A}
    (valid : lo.val ≤ (hi.getD lo).val)
    (init : view s n es) (ha : a.val < n) (hb : b.val < n)
    (run : repetition.«repeat» sink s expr a b lo hi = .ok (.Ok (),t))
    {X : Type} {label : A → Fragment.Rel X} (id : label eps = Eq) :
    ∃ len delta, view t (n+len) (es ++ delta) ∧
      Fragment.Refines (holds label delta)
        (Fragment.arc a.val b.val fun x y =>
          ∃ k, lo.val ≤ k ∧ (∀ u, hi.map UScalar.val = some u → k ≤ u) ∧
            steps (meaning (interpret label body)) k x y)
        (block n len) := by
  let e := lower eps body lo.val (hi.map UScalar.val)
  refine ⟨count e,edges eps e a.val b.val n,emitted api valid init ha hb run,?_⟩
  have well : ∀ u, hi.map UScalar.val = some u → lo.val ≤ u := by
    cases hi <;> simp_all
  have p := Thompson.correct (interpret label e) a.val b.val n ha hb
  rw [size] at p
  rw [Wiring.emitted label id]
  have law := funext fun x => funext fun y => propext
    (Repeat.correct id body lo.val (hi.map UScalar.val) well x y)
  change meaning (interpret label e) = _ at law
  rw [law] at p
  exact p

#print axioms GateStudy.RepeatProof.emitted
#print axioms GateStudy.RepeatProof.correct
end GateStudy.RepeatProof
