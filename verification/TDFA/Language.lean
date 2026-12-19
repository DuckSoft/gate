import Spec.Captures

namespace GateStudy.TDFA.Language
open Spec Spec.Path Spec.Regex

/-- An accepting walk ignores branch priority and capture values.
    Its length counts instructions, including the final accept. -/
inductive Hit (r : Program) : Fin r.size → Nat → Bytes → Nat → Prop where
  | accept {q i p} (op : r.code q = .accept) : Hit r q i p 1
  | fork {q a b d i p n} (op : r.code q = .fork a b) (side : d = a ∨ d = b)
      (next : Hit r d i p n) : Hit r q i p (n+1)
  | save {q d s i p n} (op : r.code q = .save s d)
      (next : Hit r d i p n) : Hit r q i p (n+1)
  | start {q d p n} (op : r.code q = .beginPath d)
      (next : Hit r d 0 p n) : Hit r q 0 p (n+1)
  | stop {q d i n} (op : r.code q = .endPath d)
      (next : Hit r d i [] n) : Hit r q i [] (n+1)
  | byte {q d i b p n lo hi} (op : r.code q = .byte lo hi d) (test : lo ≤ b ∧ b ≤ hi)
      (next : Hit r d (i+1) p n) : Hit r q i (b::p) (n+1)

variable {r : Program} {q : Fin r.size} {i n fuel : Nat} {p : Bytes}
  {free : List (Fin r.size)} {tags : Tags}

private theorem either (x y : Option Tags) :
    (x <|> y).isSome = true ↔ x.isSome = true ∨ y.isSome = true := by
  cases x <;> simp

theorem sound {bound : p.length * r.size + free.length ≤ fuel}
    (ok : (visit r q i p free tags fuel bound).isSome = true) :
    ∃ n, Hit r q i p n := by
  induction fuel generalizing q i p free tags with
  | zero =>
    by_cases mem : q ∈ free
    · have := List.length_pos_of_mem mem
      omega
    · simp [visit,mem] at ok
  | succ fuel ih =>
    rw [visit] at ok
    split at ok
    · cases h : r.code q <;> simp only [h] at ok
      case fail => contradiction
      case accept => exact ⟨_,.accept h⟩
      case fork =>
        rcases (either _ _).mp ok with left|right
        · obtain ⟨_,hit⟩ := ih left
          exact ⟨_,.fork h (.inl rfl) hit⟩
        · obtain ⟨_,hit⟩ := ih right
          exact ⟨_,.fork h (.inr rfl) hit⟩
      case save =>
        obtain ⟨_,hit⟩ := ih ok
        exact ⟨_,.save h hit⟩
      case beginPath =>
        split at ok
        · subst i
          obtain ⟨_,hit⟩ := ih ok
          exact ⟨_,.start h hit⟩
        · contradiction
      case endPath =>
        cases p with
        | nil =>
          obtain ⟨_,hit⟩ := ih ok
          exact ⟨_,.stop h hit⟩
        | cons => contradiction
      case byte =>
        cases p with
        | nil => contradiction
        | cons b p =>
          simp only at ok
          split at ok
          · obtain ⟨_,hit⟩ := ih ok
            exact ⟨_,.byte h (by assumption) hit⟩
          · contradiction
    · contradiction

/-- A successful walk may revisit an instruction without consuming
    input. Choose a shorter witness in that case. Once minimal, every
    excluded instruction is too expensive to occur in the tail. -/
theorem complete (hit : Hit r q i p n) (bound : p.length * r.size + free.length ≤ fuel)
    (earlier : ∀ d ∉ free, ∀ m ≤ n, ¬ Hit r d i p m) :
    (visit r q i p free tags fuel bound).isSome = true := by
  induction n using Nat.strongRecOn generalizing q i p free fuel tags with
  | ind n ih =>
    by_cases shorter : ∃ m < n, Hit r q i p m
    · obtain ⟨m,lt,h⟩ := shorter
      exact ih m lt h bound fun d no k le => earlier d no k (by omega)
    have mem : q ∈ free := by
      apply Classical.byContradiction; intro no
      exact earlier q no n (Nat.le_refl _) hit
    have rest : ∀ d ∉ free.erase q, ∀ m < n, ¬ Hit r d i p m := by
      intro d no m lt walk
      by_cases eq : d = q
      · subst d
        exact shorter ⟨m,lt,walk⟩
      · have bad : d ∉ free := fun h => no ((List.mem_erase_of_ne eq).mpr h)
        exact earlier d bad m (Nat.le_of_lt lt) walk
    cases fuel with
    | zero =>
      have := List.length_pos_of_mem mem
      omega
    | succ fuel =>
      rw [visit]
      simp only [mem,↓reduceDIte]
      cases hit with
      | accept op => simp [op]
      | fork op side next =>
        simp only [op,either]
        rcases side with rfl|rfl
        · exact .inl (ih _ (by omega) next _ (fun d no m le => rest d no m (by omega)))
        · exact .inr (ih _ (by omega) next _ (fun d no m le => rest d no m (by omega)))
      | save op next | start op next | stop op next =>
        simp only [op,List.isEmpty_nil,↓reduceIte]
        exact ih _ (by omega) next _ (fun d no m le => rest d no m (by omega))
      | byte op test next =>
        simp only [op,test]
        exact ih _ (by omega) next _ (by simp)

theorem visit_iff (r : Program) (q : Fin r.size) (i : Nat) (p : Bytes) (tags : Tags)
    (fuel : Nat) (bound : p.length * r.size + (List.finRange r.size).length ≤ fuel) :
    (visit r q i p (List.finRange r.size) tags fuel bound).isSome = true ↔
      ∃ n, Hit r q i p n := by
  exact ⟨sound,fun ⟨_,h⟩ => complete h bound (by simp)⟩

private theorem find {α : Type} (xs : List α) (f : α → Option Tags) :
    (xs.findSome? f).isSome = true ↔ ∃ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findSome?_cons,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    cases h : f x <;> simp [ih]

/-- Erasing capture values and branch priority preserves existence of
    a match at some boundary, including a start at the end of input. -/
theorem search_iff (r : Program) (p : Bytes) :
    (search r p).isSome = true ↔ ∃ i ≤ p.length, ∃ n, Hit r r.entry i (p.drop i) n := by
  unfold search
  rw [find]
  simp only [List.mem_range, Nat.lt_succ_iff, visit_iff]

end GateStudy.TDFA.Language
