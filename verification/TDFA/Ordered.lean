import Spec.Captures

/- One ordered Thompson closure at a fixed byte boundary. The reference
   search erases a PC on the current branch. The worklist erases it for
   all later branches, even when they have different capture histories. -/
namespace GateStudy.TDFA.Ordered

variable {I B : Type} [DecidableEq I]

inductive Op (I B : Type) where
  | fail
  | accept
  | jump (q : I) (write : B → B)
  | fork (a b : I)
  | consume (q : I)

inductive Choice (I B : Type) where
  | save (bank : B)
  | next (q : I) (bank : B)

abbrev Cont (I B : Type) := I → B → Option B
abbrev Search (I B : Type) := List I → Cont I B

variable (code : I → Op I B) (k : Cont I B) (back : Search I B)

/-- A capture register cannot affect whether a suffix can match. -/
def Uniform := ∀ i a b, k i a = none → k i b = none

def observe : Choice I B → Option B
  | .save t => some t
  | .next q t => k q t

def value (xs : List (Choice I B)) := xs.findSome? (observe k)

/-- The only equations needed from the independent branch-local search. -/
def Equations := ∀ (allowed : List I) (q : I) (t : B),
  back allowed q t =
    if q ∈ allowed then
      let call := back (allowed.erase q)
      match code q with
      | .fail => none
      | .accept => some t
      | .jump i f => call i (f t)
      | .fork a b => (call a t).or (call b t)
      | .consume i => k i t
    else none

/-- The free list is the complement of the shared visited set. The choice
    list records consuming transitions and accepts in DFS order. Work
    after the first accept is unobservable and truncated separately. -/
def dfs : Nat → List I → I → B → List I × List (Choice I B)
  | 0, free, _, _ => (free, [])
  | fuel+1, free, q, t =>
    if q ∈ free then
      let left := free.erase q
      match code q with
      | .fail => (left, [])
      | .accept => (left, [.save t])
      | .consume i => (left, [.next i t])
      | .jump i f => dfs fuel left i (f t)
      | .fork a b =>
        let first := dfs fuel left a t
        let second := dfs fuel first.1 b t
        (second.1, first.2 ++ second.2)
    else (free, [])

/-- A seen PC outside the active recursion stack has no unexamined
    continuation. A consuming exit must fail for every input bank. -/
def sealedAt (free : List I) (q : I) : Prop :=
  match code q with
  | .fail => True
  | .accept => False
  | .jump i _ => i ∉ free
  | .fork a b => a ∉ free ∧ b ∉ free
  | .consume i => ∀ t, k i t = none

structure Covered (allowed free : List I) : Prop where
  subset : free ⊆ allowed
  closed : ∀ q ∈ allowed, q ∉ free → sealedAt code k free q

variable {code k back} {allowed free : List I} {q : I}

omit [DecidableEq I] in
private theorem shrink {small : List I} (sub : small ⊆ free)
    (h : sealedAt code k free q) : sealedAt code k small q := by
  unfold sealedAt at *
  cases e : code q <;> rw [e] at h <;> simp only at * <;> grind

private theorem enter (cover : Covered code k allowed free) (distinct : allowed.Nodup) (clean : free.Nodup) (i : I) :
    Covered code k (allowed.erase i) (free.erase i) := by
  constructor
  · intro j mem
    have ne : j ≠ i := by rintro rfl; exact clean.not_mem_erase mem
    exact (List.mem_erase_of_ne ne).mpr (cover.subset (List.mem_of_mem_erase mem))
  · intro j mem gone
    by_cases eq : j = i
    · subst j
      exact False.elim (distinct.not_mem_erase mem)
    · have miss := mt (List.mem_erase_of_ne eq).mpr gone
      exact shrink List.erase_subset (cover.closed j (List.mem_of_mem_erase mem) miss)

private theorem leave (cover : Covered code k (allowed.erase q) free)
    (dead : sealedAt code k free q) : Covered code k allowed free := by
  refine ⟨cover.subset.trans List.erase_subset, ?_⟩
  intro i mem gone
  by_cases eq : i = q
  · exact eq.symm ▸ dead
  · exact cover.closed i ((List.mem_erase_of_ne eq).mpr mem) gone

private theorem revisit {allowed : List I} {q : I} (eqs : Equations code k back)
    (cover : Covered code k allowed free) (distinct : allowed.Nodup)
    (clean : free.Nodup) (gone : q ∉ free) (t : B) : back allowed q t = none := by
  rw [eqs]
  split
  · rename_i inside
    have sealed' := cover.closed q inside gone
    have sub := enter cover distinct clean q
    rw [List.erase_of_not_mem gone] at sub
    have again (i) (skip : i ∉ free) (bank) : back (allowed.erase q) i bank = none :=
      revisit eqs sub (distinct.erase q) clean skip bank
    unfold sealedAt at sealed'
    cases e : code q <;> rw [e] at sealed' <;> simp only at sealed' ⊢
    · exact again _ sealed' _
    · rw [again _ sealed'.1, again _ sealed'.2]; rfl
    · exact sealed' _
  · rfl
termination_by allowed.length
decreasing_by
  have inside : q ∈ allowed := by assumption
  rw [List.length_erase_of_mem inside]
  have := List.length_pos_of_mem inside
  omega


private theorem fewer (code : I → Op I B) (free : List I) (q : I) (t : B) (fuel : Nat) :
    (dfs code fuel free q t).1 ⊆ free ∧
    (free.Nodup → (dfs code fuel free q t).1.Nodup) := by
  induction fuel generalizing free q t with
  | zero => exact ⟨List.Subset.refl _,id⟩
  | succ fuel ih =>
    rw [dfs]
    split
    · have stop : free.erase q ⊆ free ∧ (free.Nodup → (free.erase q).Nodup) :=
        ⟨List.erase_subset,List.Nodup.erase q⟩
      cases code q with
      | jump i f =>
        have a := ih (free.erase q) i (f t)
        exact ⟨a.1.trans stop.1, a.2 ∘ stop.2⟩
      | fork a b =>
        have x := ih (free.erase q) a t
        have y := ih (dfs code fuel (free.erase q) a t).1 b t
        exact ⟨(y.1.trans x.1).trans stop.1, y.2 ∘ x.2 ∘ stop.2⟩
      | _ => exact stop
    · exact ⟨List.Subset.refl _,id⟩

private theorem removed (code : I → Op I B) (free : List I) (clean : free.Nodup)
    (q : I) (t : B) (fuel : Nat) (room : 0 < fuel ∨ q ∉ free) :
    q ∉ (dfs code fuel free q t).1 := by
  cases fuel with
  | zero => exact room.resolve_left (Nat.lt_irrefl _)
  | succ fuel =>
    rw [dfs]
    split
    · cases code q with
      | jump i f =>
        exact fun h => clean.not_mem_erase ((fewer code (free.erase q) i (f t) fuel).1 h)
      | fork a b =>
        have x := fewer code (free.erase q) a t fuel
        have y := fewer code (dfs code fuel (free.erase q) a t).1 b t fuel
        exact fun h => clean.not_mem_erase ((y.1.trans x.1) h)
      | _ => exact clean.not_mem_erase
    · assumption

private theorem done_after (code : I → Op I B) (cover : Covered code k allowed free)
    (clean : free.Nodup) (pc : I) (t : B) (fuel : Nat) (room : allowed.length ≤ fuel) :
    pc ∉ (dfs code fuel free pc t).1 :=
  removed code free clean pc t fuel (by
    by_cases h : pc ∈ free
    · exact Or.inl (Nat.lt_of_lt_of_le (List.length_pos_of_mem (cover.subset h)) room)
    · exact Or.inr h)

/-- Global deduplication preserves the actual capture history selected
    by backtracking. On failure it
    also establishes the invariant needed for the next alternative. -/
theorem dfs_correct (eqs : Equations code k back) (uniform : Uniform k)
    (cover : Covered code k allowed free) (distinct : allowed.Nodup) (clean : free.Nodup)
    (pc : I) (t : B) (fuel : Nat) (room : allowed.length ≤ fuel) :
    value k (dfs code fuel free pc t).2 = back allowed pc t ∧
    (back allowed pc t = none → Covered code k allowed (dfs code fuel free pc t).1) := by
  induction fuel generalizing allowed free pc t with
  | zero =>
    have gone : pc ∉ free := fun h => by
      have := List.length_pos_of_mem (cover.subset h)
      omega
    exact ⟨(revisit eqs cover distinct clean gone t).symm,fun _ => cover⟩
  | succ fuel ih =>
    by_cases present : pc ∈ free
    · have inside := cover.subset present
      have smaller : (allowed.erase pc).length ≤ fuel := by
        rw [List.length_erase_of_mem inside]
        omega
      have sub := enter cover distinct clean pc
      have uniq := distinct.erase pc
      have fresh := clean.erase pc
      rw [dfs,ite_eq_left present,eqs,ite_eq_left inside]
      cases e : code pc with
      | fail => exact ⟨rfl,fun _ => leave sub (by simp [sealedAt,e])⟩
      | accept => exact ⟨rfl,by simp⟩
      | consume i =>
        refine ⟨?_,fun h => leave sub ?_⟩
        · simp [value, observe]
        rw [sealedAt,e]
        exact fun bank => uniform i t bank h
      | jump i f =>
        have h := ih sub uniq fresh i (f t) smaller
        refine ⟨h.1,fun fail => leave (h.2 fail) ?_⟩
        rw [sealedAt,e]
        exact done_after code sub fresh i (f t) fuel smaller
      | fork a b =>
        let first := dfs code fuel (free.erase pc) a t
        have left := ih sub uniq fresh a t smaller
        have right_clean := (fewer code (free.erase pc) a t fuel).2 fresh
        simp only [value,List.findSome?_append] at left ⊢
        rw [left.1]
        cases d : back (allowed.erase pc) a t with
        | some answer => exact ⟨rfl,by simp⟩
        | none =>
          have midway := left.2 d
          have right := ih midway uniq right_clean b t smaller
          refine ⟨right.1,fun fail => leave (right.2 fail) ?_⟩
          rw [sealedAt,e]
          have noA := done_after code sub fresh a t fuel smaller
          have noB := done_after code midway right_clean b t fuel smaller
          exact ⟨fun h => noA ((fewer code first.1 b t fuel).1 h),noB⟩
    · rw [dfs,ite_eq_right present]
      exact ⟨(revisit eqs cover distinct clean present t).symm,fun _ => cover⟩

abbrev Thread (I B : Type) := I × B

/-- Pending threads come before the fresh start at this boundary. -/
def forest (code : I → Op I B) (fuel : Nat) (free : List I) : List (Thread I B) → List (Choice I B)
  | [] => []
  | (pc,t) :: todo =>
    let first := dfs code fuel free pc t
    first.2 ++ forest code fuel first.1 todo

private theorem forest_correct (eqs : Equations code k back) (uniform : Uniform k)
    (cover : Covered code k allowed free) (distinct : allowed.Nodup) (clean : free.Nodup)
    (todo : List (Thread I B)) :
    value k (forest code allowed.length free todo) =
      todo.findSome? (fun th => back allowed th.1 th.2) := by
  induction todo generalizing free with
  | nil => rfl
  | cons th todo ih =>
    obtain ⟨q,t⟩ := th
    obtain ⟨result,inv⟩ := dfs_correct eqs uniform cover distinct clean q t _ (Nat.le_refl _)
    rw [forest, value,List.findSome?_append, List.findSome?_cons]
    unfold value at result
    rw [result]
    dsimp only
    cases h : back allowed q t with
    | some _ => rfl
    | none => exact ih (inv h) ((fewer code free q t allowed.length).2 clean)

structure Frontier (I B : Type) where
  pending : List (Thread I B)
  saved : Option B

def Frontier.run (f : Frontier I B) (k : Cont I B) :=
  (f.pending.findSome? (fun th => k th.1 th.2)).or f.saved

/-- Stop at the first accept, retaining earlier successors. Keep the
    first capture history of each successor and discard later duplicates. -/
def pack (seen : List I) (fallback : Option B) : List (Choice I B) → Frontier I B
  | [] => ⟨[],fallback⟩
  | .save t :: _ => ⟨[],some t⟩
  | .next q t :: xs =>
    if q ∈ seen then pack seen fallback xs
    else
      let rest := pack (q :: seen) fallback xs
      ⟨(q,t) :: rest.pending, rest.saved⟩

theorem pack_correct (uniform : Uniform k) (seen : List I)
    (failed : ∀ q ∈ seen, ∀ t, k q t = none) (fallback : Option B) (xs : List (Choice I B)) :
    (pack seen fallback xs).run k = (value k xs).or fallback := by
  induction xs generalizing seen with
  | nil => rfl
  | cons item xs ih =>
    cases item with
    | save _ => rfl
    | next q t =>
      rw [pack]
      split
      · rename_i mem
        rw [ih seen failed]
        simp [value, observe, failed q mem t]
      · cases h : k q t with
        | some _ => simp [Frontier.run,value,observe,h]
        | none =>
          have missed : ∀ j ∈ q :: seen, ∀ tags, k j tags = none := by
            intro j mem
            rcases List.mem_cons.mp mem with rfl | prior
            · exact fun tags => uniform _ _ tags h
            · exact failed j prior
          simpa [Frontier.run,value,observe,h] using ih _ missed

def advance (code : I → Op I B) (all : List I) (f : Frontier I B) :=
  pack [] f.saved (forest code all.length all f.pending)

/-- For any ordered threads and fallback, one global closure and one
    global successor set preserve the first successful backtracking bank. -/
theorem advance_correct (eqs : Equations code k back) (uniform : Uniform k)
    (distinct : allowed.Nodup) (f : Frontier I B) :
    (advance code allowed f).run k = f.run (back allowed) := by
  have start : Covered code k allowed allowed :=
    ⟨List.Subset.refl _,fun _ hit miss => False.elim (miss hit)⟩
  rw [advance, pack_correct uniform _ (by simp), forest_correct eqs uniform start distinct distinct]
  rfl

end GateStudy.TDFA.Ordered
