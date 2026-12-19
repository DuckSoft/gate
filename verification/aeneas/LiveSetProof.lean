import LiveProof
import PlainProof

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

/-- Seed coverage and reversed graph edges are the caller's obligations.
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
  | noGroups (empty : ∀ i, (rules i).matcher.groups = [])
  | noLive {Budget Error : Type} {charge : live.Budget Budget Error}
      {graph final : Rows} {work : List Job}
      (calls : Calls charge graph work final) (root : contents final 0#usize = [])
      (ends : ∀ (q : Usize) a, rows.val[q.val]? = some a → ∀ (i : Fin n),
        (v.output a).map UScalar.val = some i.val → (rules i).matcher.groups ≠ [] →
        ∃ j ∈ work, j.1.val = i.val ∧ q ∈ j.2.val)
      (edges : ∀ (q : Usize) a, rows.val[q.val]? = some a → ∀ b, Path.graphic b →
        Step graph (v.edge a (column 0 b)).1 q)

def Plain.info (mode : Plain rules v rows) : PlainProof.NoTags rules v rows := by
  cases mode with
  | noGroups empty =>
    exact ⟨fun _ _ => False,fun _ => id,
      fun _ _ _ i _ requested => (requested (empty i)).elim,fun _ _ _ _ _ _ h => h⟩
  | noLive calls root ends edges => exact noTags calls root ends edges

#print axioms members
#print axioms noTags
#print axioms Plain.info
end GateStudy.LiveSetProof
