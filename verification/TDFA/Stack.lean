import TDFA.Symbolic

namespace GateStudy.TDFA.Stack
open Ordered
variable {I B : Type} [DecidableEq I] (code : I → Op I B)

/-- The recursive specification budgets each branch separately.
    Once fuel covers the free PCs its result is independent of that budget. -/
theorem stable (fuel : Nat) (free : List I) (q : I) (t : B) (room : free.length ≤ fuel) :
    (dfs code fuel free q t).1.length ≤ free.length ∧
    dfs code (fuel+1) free q t = dfs code fuel free q t := by
  induction fuel generalizing free q t with
  | zero =>
    have empty : free = [] := by simpa using room
    subst free
    simp [dfs]
  | succ fuel ih =>
    by_cases mem : q ∈ free
    · have h : (free.erase q).length < free.length := by
        rw [List.length_erase_of_mem mem]
        have := List.length_pos_of_mem mem
        omega
      have enough : (free.erase q).length ≤ fuel := by omega
      cases e : code q
      case jump a f =>
        obtain ⟨small,same⟩ := ih _ a (f t) enough
        rw [dfs,dfs]
        simp only [mem,e,↓reduceIte,same]
        exact ⟨Nat.le_trans small (Nat.le_of_lt h),trivial⟩
      case fork a b =>
        obtain ⟨small,same⟩ := ih _ a t enough
        obtain ⟨smaller,other⟩ := ih _ b t (Nat.le_trans small enough)
        rw [dfs,dfs]
        simp only [mem,e,↓reduceIte,same,other]
        exact ⟨Nat.le_trans smaller (Nat.le_trans small (Nat.le_of_lt h)),trivial⟩
      all_goals
        simp only [dfs,mem,e,↓reduceIte]
        exact ⟨Nat.le_of_lt h,trivial⟩
    · simp [dfs,mem]

/-- Stack order is top first. An accept immediately drops remaining work.
    Earlier distinct consuming successors retain their first histories. -/
def run (free seen : List I) (fallback : Option B) (todo : List (Thread I B)) : Frontier I B :=
  match todo with
  | [] => ⟨[],fallback⟩
  | (q,t)::rest =>
    if _h : q ∈ free then
      let left := free.erase q
      match code q with
      | .fail => run left seen fallback rest
      | .accept => ⟨[],some t⟩
      | .jump i f => run left seen fallback ((i,f t)::rest)
      | .fork a b => run left seen fallback ((a,t)::(b,t)::rest)
      | .consume i =>
        if i ∈ seen then run left seen fallback rest
        else
          let next := run left (i::seen) fallback rest
          ⟨(i,t)::next.pending,next.saved⟩
    else run free seen fallback rest
termination_by 2 * free.length + todo.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    try
      have pos := List.length_pos_of_mem _h
      simp only [List.length_erase_of_mem _h]
    omega

theorem fused (free seen : List I) (fallback : Option B) (todo : List (Thread I B))
    (fuel : Nat) (room : free.length ≤ fuel) :
    run code free seen fallback todo = pack seen fallback (forest code fuel free todo) := by
  cases todo with
  | nil => rw [run]; rfl
  | cons th rest =>
    obtain ⟨q,t⟩ := th
    rw [run,forest,← (stable code fuel free q t room).2,dfs]
    by_cases mem : q ∈ free
    · have h := List.length_pos_of_mem mem
      have enough : (free.erase q).length ≤ fuel := by
        rw [List.length_erase_of_mem mem]; omega
      cases op : code q <;> simp only [mem,↓reduceDIte,↓reduceIte,List.nil_append]
      case fail => exact fused _ _ _ _ _ enough
      case accept => rfl
      case jump i f =>
        rw [fused _ _ _ _ fuel enough,forest]
      case fork a b =>
        rw [fused _ _ _ _ fuel enough,forest,forest,List.append_assoc]
      case consume i =>
        rw [List.cons_append,List.nil_append,pack]
        split
        · exact fused _ _ _ _ _ enough
        · rw [fused _ _ _ _ fuel enough]
    · simp only [mem,↓reduceDIte,↓reduceIte,List.nil_append]
      exact fused _ _ _ _ _ room
termination_by 2 * free.length + todo.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    try rw [List.length_erase_of_mem mem]
    omega

/-- A closed region without consuming exits or accepts. Cycles and
    writes within the region cannot add any observable thread. -/
def Silent (q : I) : Prop :=
  ∃ dead : I → Prop, dead q ∧ ∀ i, dead i →
    match code i with
    | .fail => True
    | .jump j _ => dead j
    | .fork a b => dead a ∧ dead b
    | _ => False

theorem silent_dfs (fuel : Nat) (free : List I) (q : I) (t : B) (h : Silent code q) :
    (dfs code fuel free q t).2 = [] := by
  obtain ⟨dead,here,closed⟩ := h
  induction fuel generalizing free q t with
  | zero => rfl
  | succ fuel ih =>
    rw [dfs]
    split
    · have next := closed q here
      cases e : code q <;> rw [e] at next <;> simp only at next ⊢
      case jump => exact ih _ _ _ next
      case fork => rw [ih _ _ _ next.1,ih _ _ _ next.2]; rfl
    · rfl

theorem omit_last (free seen : List I) (fallback : Option B) (todo : List (Thread I B))
    (q : I) (t : B) (silent : Silent code q) :
    run code free seen fallback (todo ++ [(q,t)]) = run code free seen fallback todo := by
  rw [fused _ _ _ _ _ free.length (by omega),fused _ _ _ _ _ free.length (by omega)]
  have same (fuel : Nat) (xs : List (Thread I B)) (left : List I) :
      forest code fuel left (xs ++ [(q,t)]) = forest code fuel left xs := by
    induction xs generalizing left with
    | nil => simp [forest,silent_dfs code fuel left q t silent]
    | cons a xs ih => obtain ⟨_,_⟩ := a; simp only [List.cons_append,forest,ih]
  rw [same]

open Spec Spec.Regex
variable (r : Program) {w : Nat} (slots : Fin w → Nat)

/-- The explicit stack starts with the earlier threads on top. A fresh
    start is tried last, unless a fallback exists or anchoring rules it out. -/
def execute (anchored start : Bool) (look : Option UInt8) (f : Frontier (PC r) (Sources w)) :=
  let stack := if !f.saved.isSome && (start || !anchored) then
      f.pending ++ [(r.entry,fun _ => Source.unset)]
    else f.pending
  run (selected r slots Source.boundary start look) (List.finRange r.size) [] f.saved stack

theorem execute_correct (anchored start : Bool) (look : Option UInt8)
    (f : Frontier (PC r) (Sources w))
    (skip : anchored = true → start = false →
      Silent (selected r slots Source.boundary false look) r.entry) :
    execute r slots anchored start look f = symbolic r slots start look f := by
  unfold execute symbolic advance
  rw [← fused _ _ _ _ _ _ (Nat.le_refl _)]
  cases f with
  | mk pending saved =>
    cases saved with
    | some => simp [startWith]
    | none =>
      cases start <;> cases anchored <;> simp [startWith]
      exact (omit_last _ _ _ _ _ _ _ (skip rfl rfl)).symm

end GateStudy.TDFA.Stack
