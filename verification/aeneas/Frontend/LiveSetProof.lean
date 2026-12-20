import Shared.PlanGroups
import Frontend.ReverseProof
import Frontend.LiveProof
import Frontend.PlainProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.ControlProof GateStudy.LiveProof
namespace GateStudy.LiveSetProof

variable {B E : Type} {inst : live.Budget B E} {pred sets : Rows}

abbrev Job := Usize × Slice Usize

/-- Successful calls in declaration order. The budget can reject a job
    but has no access to the queue, predecessor graph or output sets. -/
inductive Calls (inst : live.Budget B E) (pred : Rows) : List Job → Rows → Prop
  | start {s} (empty : ∀ q, contents s q = []) : Calls inst pred [] s
  | add {s t jobs id seeds u z} (prev : Calls inst pred jobs s)
      (unique : ∀ j ∈ jobs, j.1 ≠ id)
      (run : live.propagate inst pred s id seeds u = .ok (.Ok (),t,z)) :
      Calls inst pred (jobs ++ [(id,seeds)]) t

/-- Enumerating the end lists visits every rule in declaration order.
    The skip test is the nonempty-group bit on the compiled plan. -/
inductive Schedule (inst : live.Budget B E) (pred : Rows) (used : Nat → Prop) :
    List Queue → List Job → Rows → Prop
  | start {s} (empty : ∀ q, contents s q = []) : Schedule inst pred used [] [] s
  | skip {xs jobs s v} (prev : Schedule inst pred used xs jobs s)
      (unused : ¬ used xs.length) : Schedule inst pred used (xs ++ [v]) jobs s
  | add {xs jobs s t id v u z} (prev : Schedule inst pred used xs jobs s)
      (index : id.val = xs.length) (use : used xs.length)
      (run : live.propagate inst pred s id v.slice u = .ok (.Ok (),t,z)) :
      Schedule inst pred used (xs ++ [v]) (jobs ++ [(id,v.slice)]) t

variable {used : Nat → Prop} {xs : List Queue} {work : List Job}

theorem Schedule.calls (s : Schedule inst pred used xs work sets) :
    Calls inst pred work sets ∧ ∀ j ∈ work, j.1.val < xs.length := by
  induction s with
  | start empty => exact ⟨.start empty,by simp⟩
  | skip _ _ ih =>
    refine ⟨ih.1,fun j h => ?_⟩
    simpa using Nat.lt_succ_of_lt (ih.2 j h)
  | add _ idx _ run ih =>
    refine ⟨.add ih.1 ?_ run,?_⟩
    · intro j h eq
      have lt := ih.2 j h
      rw [eq,idx] at lt
      exact Nat.lt_irrefl _ lt
    · intro j h
      rcases List.mem_append.mp h with old | last
      · simpa using Nat.lt_succ_of_lt (ih.2 j old)
      obtain rfl := List.mem_singleton.mp last
      simp [idx]

theorem Schedule.seed (s : Schedule inst pred used xs work sets)
    (i q : Usize) (use : used i.val) (v : Queue) (at_i : xs[i.val]? = some v)
    (mem : q ∈ v.val) : ∃ j ∈ work, j.1 = i ∧ q ∈ j.2.val := by
  induction s with
  | start => simp at at_i
  | @skip xs jobs s v prev skip ih =>
    have bound := (List.getElem?_eq_some_iff.mp at_i).choose
    simp at bound
    have diff : i.val ≠ xs.length := fun e => skip (e ▸ use)
    exact ih ((List.getElem?_append_left (by omega)).symm.trans at_i)
  | @add xs jobs s t id item u z prev idx _ run ih =>
    by_cases small : i.val < xs.length
    · obtain ⟨j,h,ok⟩ := ih ((List.getElem?_append_left small).symm.trans at_i)
      exact ⟨j,List.mem_append_left _ h,ok⟩
    · have bound := (List.getElem?_eq_some_iff.mp at_i).choose
      simp at bound
      have eq : i.val = xs.length := by omega
      rw [List.getElem?_append_right (by omega),eq,Nat.sub_self] at at_i
      obtain rfl := Option.some.inj at_i
      exact ⟨(id,item.slice),by simp,UScalar.eq_of_val_eq (idx.trans eq.symm),mem⟩

theorem seeds {A : Type} {w : View A (Option U32)} {rows : Slice A} {ends : Rows}
    (scan : ReverseProof.Scan w rows.val pred ends)
    (s : Schedule inst pred used ends.val work sets)
    (q : Usize) (a : A) (cell : rows.val[q.val]? = some a) (i : Nat)
    (win : (w.output a).map UScalar.val = some i) (use : used i) :
    ∃ j ∈ work, j.1.val = i ∧ q ∈ j.2.val := by
  obtain ⟨id,original,rfl⟩ := Option.map_eq_some_iff.mp win
  have cast : (UScalar.cast .Usize id).val = id.val := by scalar_tac
  obtain ⟨v,at_i,mem⟩ := (ReverseProof.coverage scan q a cell).2 (UScalar.cast .Usize id)
    (by rw [cast,original]; rfl)
  obtain ⟨j,h,eq,seed⟩ := s.seed _ _ (by rwa [cast]) v at_i mem
  exact ⟨j,h,by rw [eq,cast],seed⟩

#print axioms Schedule.calls
#print axioms Schedule.seed
#print axioms seeds

theorem members {jobs} (log : Calls inst pred jobs sets) (q k : Usize) :
    k ∈ contents sets q ↔ ∃ j ∈ jobs, j.1 = k ∧ Reach pred j.2.val q := by
  induction log generalizing q k with
  | start empty => simp [empty]
  | @add s t jobs id seeds u z prev unique run ih =>
    have fresh : ∀ v, ¬ marked s id v := by
      rintro v ⟨set,at_v,last⟩
      have h : id ∈ contents s v := by
        simp [contents,at_v]
        exact List.mem_of_getLast? last
      obtain ⟨j,mem,eq,_⟩ := (ih v id).mp h
      exact unique j mem eq
    have update := propagate seeds fresh run q
    simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
    rcases update with ⟨hit,eq⟩|⟨miss,eq⟩
    · simp [eq,ih,hit,eq_comm]
    · simp [eq,ih,miss]

variable {n : Nat} {rules : Routing.Rules n} {S : Type}
  {v : View S (Option U32)} {rows : Slice S} {jobs : List Job}

/-- Given coverage, a dead root rules out all later capture requests.
    Jobs need only cover rules that actually require captures. -/
def noTags (log : Calls inst pred jobs sets) (empty : contents sets 0#usize = [])
    (ends : ∀ (q : Usize) a, rows.val[q.val]? = some a → ∀ (i : Fin n),
      (v.output a).map UScalar.val = some i.val → (rules i).matcher.groups ≠ [] →
      ∃ j ∈ jobs, j.1.val = i.val ∧ q ∈ j.2.val)
    (edges : ∀ (q : Usize) a, rows.val[q.val]? = some a → ∀ b, Path.graphic b →
      Step pred (v.edge a (column 0 b)).1 q) : PlainProof.NoTags rules v rows where
  live q i := ∃ k ∈ contents sets q, k.val = i.val
  root := by simp [empty]
  seed q a read i win use := by
    obtain ⟨j,mem,eq,seed⟩ := ends q a read i win use
    exact ⟨j.1,(members log q _).mpr ⟨j,mem,rfl,.seed seed⟩,eq⟩
  back q a read b hb i h := by
    obtain ⟨k,hit,eq⟩ := h
    obtain ⟨j,mem,id,reach⟩ := (members log _ k).mp hit
    exact ⟨k,(members log q k).mpr ⟨j,mem,id,.step reach (edges q a read b hb)⟩,eq⟩

/-- The two ways tagged::compile can return no tagged machine. When
    there are no requested groups, no liveness traversal runs at all. -/
inductive Plain (rules : Routing.Rules n) (v : View S (Option U32)) (rows : Slice S) where
  | noGroups (plans : PlanGroups.Table) (aligned : PlanGroups.Aligned rules plans)
      (test : generator.plans.any_groups plans = .ok false)
  | noLive (plans : PlanGroups.Table) (aligned : PlanGroups.Aligned rules plans)
      {Budget Error : Type} {charge : live.Budget Budget Error}
      {graph final : Rows} {work : List Job} {ends : Rows}
      (scan : ReverseProof.Scan v rows.val graph ends)
      (schedule : Schedule charge graph (PlanGroups.used plans) ends.val work final)
      (root : contents final 0#usize = [])

def Plain.table : Plain rules v rows → PlanGroups.Table
  | .noGroups plans .. | .noLive plans .. => plans

theorem Plain.aligned (mode : Plain rules v rows) : PlanGroups.Aligned rules mode.table := by
  cases mode with
  | noGroups _ h _ | noLive _ h _ _ _ => exact h

def Plain.info (mode : Plain rules v rows) : PlainProof.NoTags rules v rows := by
  cases mode with
  | noGroups _ h test =>
    exact ⟨fun _ _ => False,fun _ => id,
      fun _ _ _ i _ requested => (requested (PlanGroups.empty h test i)).elim,fun _ _ _ _ _ _ h => h⟩
  | noLive _ h scan schedule root =>
    exact noTags schedule.calls.1 root
      (fun q a cell i win requested => seeds scan schedule q a cell i.val win
        ((PlanGroups.active h i).mpr requested))
      (fun q a cell => ReverseProof.graphic scan q a cell)

#print axioms Plain.aligned
#print axioms members
#print axioms noTags
#print axioms Plain.info
end GateStudy.LiveSetProof
