import Frontend.LiveSetProof

open Aeneas Aeneas.Std Aeneas.Std.WP GateStudy.LiveProof GateStudy.LiveSetProof
namespace GateStudy.LiveOrderProof
variable {B E : Type} {inst : live.Budget B E} {pred sets : Rows} {jobs : List Job}

/-- Forward reachability can only discard trackers. The order is
    inherited from the jobs, independent of graph traversal order. -/
theorem order (log : Calls inst pred jobs sets) (q d : Usize) (edge : Step pred d q) :
    (contents sets q).Nodup ∧ (contents sets d).Sublist (contents sets q) := by
  induction log with
  | start empty => simp [empty]
  | @add s t jobs id seeds u z prev unique run ih =>
    have absent : ∀ v, id ∉ contents s v := by
      intro v h
      obtain ⟨j,mem,eq,_⟩ := (members prev v id).mp h
      exact unique j mem eq
    have fresh : ∀ v, ¬ marked s id v := by
      rintro v ⟨set,at_v,last⟩
      apply absent v
      simp [contents,at_v]
      exact List.mem_of_getLast? last
    have update := propagate seeds fresh run
    obtain ⟨nd,sub⟩ := ih
    rcases update q with ⟨_,eq⟩|⟨miss,eq⟩ <;> rw [eq]
    · constructor
      · simp [List.nodup_append,nd]
        intro a ha eq
        exact absent q ((show a = id by scalar_tac) ▸ ha)
      · rcases update d with ⟨_,hd⟩|⟨_,hd⟩ <;> rw [hd]
        · exact sub.append_right _
        · exact sub.trans (List.sublist_append_left _ _)
    · refine ⟨nd,?_⟩
      rcases update d with ⟨hit,hd⟩|⟨_,hd⟩
      · exact (miss (.step hit edge)).elim
      · rwa [hd]

/-- A cursor moves only forward through the source IDs. Each destination
    ID is found before the end, without skipping any requested ID. -/
def Ordered {α : Type} [BEq α] (src dst : List α) : Prop :=
  dst.Pairwise (fun x y => src.idxOf x < src.idxOf y)

private theorem sorted {α : Type} [BEq α] [LawfulBEq α] (src : List α) (nd : src.Nodup) :
    Ordered src src := by
  induction src with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have skip : ∀ x ∈ xs, (a::xs).idxOf x = xs.idxOf x + 1 := by
      intro x hx
      have neq : a ≠ x := fun eq => fresh (eq.symm ▸ hx)
      simp [neq]
    constructor
    · intro x hx
      rw [skip x hx]
      simp
    · exact (ih rest).imp_of_mem (by
        intro x y hx hy lt
        rw [skip x hx,skip y hy]
        omega)

theorem ordered (log : Calls inst pred jobs sets) (q d : Usize) (edge : Step pred d q) :
    Ordered (contents sets q) (contents sets d) := by
  obtain ⟨nd,sub⟩ := order log q d edge
  exact (sorted _ nd).sublist sub

theorem seek (src : Slice Usize) (id cursor : Usize) (nd : src.val.Nodup)
    (mem : id ∈ src.val) (lo : cursor.val ≤ src.val.idxOf id) :
    live.seek_loop src cursor id ⦃ j => j.val = src.val.idxOf id ⦄ := by
  have bound := List.idxOf_lt_length_iff.mpr mem
  have here : cursor.val < src.val.length := by omega
  have iff' : src.val[cursor.val] = id ↔ cursor.val = src.val.idxOf id := by
    rw [← nd.getElem_inj_iff (hi := here) (hj := bound)]
    rw [List.getElem_idxOf bound]
  rw [live.seek_loop.eq_def]
  step
  split
  · have less : cursor.val < src.val.idxOf id := lt_of_le_of_ne lo (by intro e; have := iff'.mpr e; simp_all)
    step
    apply seek src id _ nd mem
    scalar_tac
  · simp; apply iff'.mp; grind
termination_by src.val.idxOf id - cursor.val
decreasing_by scalar_tac

/-- Postcondition for the sequence of calls made by the edge builder.
    The next call starts at the preceding result, including across gaps. -/
def Aligned (source : Slice Usize) (cursor : Usize) : List Usize → Prop
  | [] => True
  | k::ks => live.seek source cursor k ⦃ j =>
      j.val = source.val.idxOf k ∧ source.val[j.val]? = some k ∧ Aligned source j ks ⦄

theorem align (log : Calls inst pred jobs sets) (q d : Usize) (edge : Step pred d q)
    (source : Slice Usize) (actual : source.val = contents sets q) :
    Aligned source 0#usize (contents sets d) := by
  obtain ⟨nd,sub⟩ := order log q d edge
  have increasing := ordered log q d edge
  rw [← actual] at nd sub increasing
  suffices go : ∀ xs, xs ⊆ source.val → Ordered source.val xs →
      ∀ cursor : Usize, (∀ k ∈ xs, cursor.val ≤ source.val.idxOf k) →
        Aligned source cursor xs from
    go _ sub.subset increasing _ (by simp)
  intro xs
  induction xs with
  | nil => intros; trivial
  | cons k ks ih =>
    intro inside sorted cursor below
    have mem := inside (List.mem_cons_self ..)
    rw [Aligned]
    apply spec_mono (seek source k cursor nd mem (below _ (List.mem_cons_self ..)))
    intro j at_j
    refine ⟨at_j,by rw [at_j]; exact List.getElem?_idxOf mem,?_⟩
    obtain ⟨gt,rest⟩ := List.pairwise_cons.mp sorted
    apply ih (fun _ h => inside (List.mem_cons_of_mem _ h)) rest
    intro x hx
    rw [at_j]
    exact (gt _ hx).le

#print axioms order
#print axioms ordered
#print axioms seek
#print axioms align
end GateStudy.LiveOrderProof
