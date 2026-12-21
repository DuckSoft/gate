import Spec.Transform

/-!
# Algebraic & Security Proofs for Upstream Request Transformation (Issue #42)

Proves all specification properties for `GateStudy.Spec.Transform`:
1. `transparent_identity` — `Preserve` keeps raw query byte-for-byte, including bare `?`.
2. `discard_ignores_input` — `Discard and assign` (`only []`) ignores any incoming query.
3. `ordered_byte_preservation` — retained fields form a sublist of `splitAmp q` verbatim.
4. `query_confinement` — every retained field passes `sel` and is disjoint from `assigned`.
5. `query_unique_assignment` — every assigned key appears once in `set` order and never in `kept`.
6. `edited_query_idempotent` — for any well-formed query plan with fixed values, running
   `transformQuery` twice yields the exact same output.
7. `header_confinement`, `header_removed_absent`, `header_unique_assignment`,
   `header_origin_no_fabricate`, and `header_idempotent`.
8. `retry_equivalence`, `denied_never_transforms`, and `non_interference_action`.
-/

namespace GateStudy.Proof.Transform
open GateStudy.Spec GateStudy.Spec.Path GateStudy.Spec.Transform

/-! ## 1. Small Stdlib Helpers (Zero Mathlib Dependency) -/

private theorem contains_eq_false_iff_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} : xs.contains a = false ↔ a ∉ xs := by
  rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]

private theorem nodup_map_inj {α β : Type} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) :
    ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    intro x hx y hy hfeq
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨y, hy', hfeq.symm⟩)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨x, hx', hfeq⟩)
      · exact ih hnd.2 x hx' y hy' hfeq

/-! ## 2. Percent-Encoding & Unreserved Helpers -/

private theorem unreserved_ne_amp {b : UInt8} (h : Path.unreserved b = true) : b ≠ 38 := by
  intro heq; subst heq; simp [Path.unreserved] at h

private theorem unreserved_ne_eq {b : UInt8} (h : Path.unreserved b = true) : b ≠ 61 := by
  intro heq; subst heq; simp [Path.unreserved] at h

private theorem unreserved_ne_pct {b : UInt8} (h : Path.unreserved b = true) : b ≠ 37 := by
  intro heq; subst heq; simp [Path.unreserved] at h

private theorem hex_ne_amp {n : Nat} (hn : n < 16) : Path.hex n ≠ 38 := by
  unfold Path.hex
  split <;> intro h <;> have := congrArg UInt8.toNat h <;>
    simp [UInt8.toNat_ofNat'] at this <;> omega

private theorem escape_no_amp (b : UInt8) : (38 : UInt8) ∉ Path.escape b := by
  have h1 : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have h2 : b.toNat % 16 < 16 := by omega
  simp only [Path.escape, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h | h)
  · exact absurd h (by decide)
  · exact hex_ne_amp h1 h.symm
  · exact hex_ne_amp h2 h.symm

theorem encodeComponent_no_amp (val : Bytes) : (38 : UInt8) ∉ encodeComponent val := by
  induction val with
  | nil => simp [encodeComponent]
  | cons b bs ih =>
    simp only [encodeComponent, List.flatMap_cons, List.mem_append]
    rintro (h | h)
    · split at h
      · rename_i hu
        simp only [List.mem_singleton] at h
        exact unreserved_ne_amp hu h.symm
      · exact escape_no_amp b h
    · exact ih h

theorem decodeOne_unreserved {k : Bytes} (hk : k.all Path.unreserved = true) :
    decodeOne k = some k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hk
    have hne : b ≠ 37 := unreserved_ne_pct hk.1
    rw [decodeOne.eq_def]
    simp only [hne, ↓reduceIte, ih hk.2, Option.bind_eq_bind, Option.bind_some, pure]

private theorem fieldName_encodeAssignment {k v : Bytes} (hk : validQueryName k = true) :
    fieldName (encodeAssignment (k, v)) = k := by
  simp only [validQueryName, Bool.and_eq_true] at hk
  have hall : ∀ b ∈ k, (b != 61) = true := fun b hb => by
    have hu := List.all_eq_true.mp hk.2 b hb
    simp [unreserved_ne_eq hu]
  unfold fieldName encodeAssignment
  rw [List.append_assoc, List.takeWhile_append_of_pos hall]
  simp

private theorem encodeAssignment_no_amp {k v : Bytes} (hk : validQueryName k = true) :
    (38 : UInt8) ∉ encodeAssignment (k, v) := by
  simp only [validQueryName, Bool.and_eq_true] at hk
  simp only [encodeAssignment, List.mem_append, List.mem_singleton]
  rintro ((h | h) | h)
  · exact unreserved_ne_amp (List.all_eq_true.mp hk.2 _ h) rfl
  · exact absurd h (by decide)
  · exact encodeComponent_no_amp v h

private theorem encodeAssignment_nonempty {k v : Bytes} :
    !(encodeAssignment (k, v)).isEmpty = true := by
  simp [encodeAssignment]

/-! ## 3. Split / Join Roundtrip on `&`-Free Non-Empty Segments -/

private theorem splitOn_eq_singleton {xs : Bytes} (h : (38 : UInt8) ∉ xs) :
    xs.splitOn 38 = [xs] := by
  have hnot : ∀ b ∈ xs, (b == (38 : UInt8)) = false := fun b hb => by
    simp only [beq_eq_false_iff_ne]
    intro heq; exact h (heq ▸ hb)
  simpa [List.splitOn] using List.splitOnP_eq_singleton hnot

private theorem splitOn_cons_ne {b : UInt8} {xs : Bytes} (hne : b ≠ 38) :
    (b :: xs).splitOn 38 = List.modifyHead (b :: ·) (xs.splitOn 38) := by
  have hbf : (b == (38 : UInt8)) = false := beq_eq_false_iff_ne.mpr hne
  simpa [List.splitOn, hbf] using List.splitOnP_cons_eq_ite_modifyHead (p := (· == (38 : UInt8))) b xs

private theorem splitOn_cons_eq (xs : Bytes) :
    ((38 : UInt8) :: xs).splitOn 38 = [] :: xs.splitOn 38 := by
  have hbt : ((38 : UInt8) == 38) = true := by decide
  simpa [List.splitOn, hbt] using List.splitOnP_cons_eq_ite_modifyHead (p := (· == (38 : UInt8))) 38 xs

private theorem splitOn_append_sep {x rest : Bytes} (hx : (38 : UInt8) ∉ x) :
    (x ++ [38] ++ rest).splitOn 38 = x :: rest.splitOn 38 := by
  induction x with
  | nil => simpa using splitOn_cons_eq rest
  | cons b bs ih =>
    have hne : b ≠ 38 := fun heq => hx (heq ▸ List.mem_cons_self)
    have hrest : (38 : UInt8) ∉ bs := fun hm => hx (List.mem_cons_of_mem b hm)
    calc
      ((b :: bs) ++ [38] ++ rest).splitOn 38
          = (b :: (bs ++ [38] ++ rest)).splitOn 38 := rfl
      _ = List.modifyHead (b :: ·) ((bs ++ [38] ++ rest).splitOn 38) := splitOn_cons_ne hne
      _ = List.modifyHead (b :: ·) (bs :: rest.splitOn 38) := by rw [ih hrest]
      _ = (b :: bs) :: rest.splitOn 38 := rfl

private theorem splitOn_no_sep (q : Bytes) : ∀ s ∈ q.splitOn 38, (38 : UInt8) ∉ s := by
  induction q with
  | nil =>
    intro s hs
    have hnil : ([] : Bytes).splitOn 38 = [[]] := rfl
    rw [hnil] at hs
    simp only [List.mem_singleton] at hs
    subst hs; simp
  | cons b bs ih =>
    by_cases h : b = 38
    · subst h
      rw [splitOn_cons_eq]
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · simp
      · exact ih s hs'
    · rw [splitOn_cons_ne h]
      cases hsp : bs.splitOn 38 with
      | nil => intro s hs; simp [List.modifyHead] at hs
      | cons hd tl =>
        intro s hs
        simp only [List.modifyHead, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · intro hmem
          rcases List.mem_cons.mp hmem with heq | hmem'
          · exact h heq.symm
          · exact ih hd (hsp ▸ List.mem_cons_self) hmem'
        · exact ih s (hsp ▸ List.mem_cons_of_mem hd hs')

theorem splitAmp_no_amp (q : Bytes) : ∀ s ∈ splitAmp q, (38 : UInt8) ∉ s := fun s hs =>
  splitOn_no_sep q s (List.mem_filter.mp hs).1

theorem splitAmp_nonempty (q : Bytes) : ∀ s ∈ splitAmp q, !s.isEmpty = true := fun _ hs =>
  (List.mem_filter.mp hs).2

theorem splitAmp_nil : splitAmp [] = [] := by decide

theorem splitAmp_joinAmp {segs : List Bytes}
    (hne : ∀ s ∈ segs, !s.isEmpty = true)
    (hno : ∀ s ∈ segs, (38 : UInt8) ∉ s) :
    splitAmp (joinAmp segs) = segs := by
  induction segs with
  | nil => exact splitAmp_nil
  | cons x xs ih =>
    have hx_ne : (!x.isEmpty) = true := hne x List.mem_cons_self
    have hx_no : (38 : UInt8) ∉ x := hno x List.mem_cons_self
    cases xs with
    | nil =>
      unfold splitAmp joinAmp
      rw [splitOn_eq_singleton hx_no]
      simp [hx_ne]
    | cons y ys =>
      have hrec := ih
        (fun s hs => hne s (List.mem_cons_of_mem x hs))
        (fun s hs => hno s (List.mem_cons_of_mem x hs))
      unfold splitAmp at hrec ⊢
      change ((joinAmp (x :: y :: ys)).splitOn 38).filter (fun s => !s.isEmpty) = x :: y :: ys
      simp only [joinAmp]
      rw [splitOn_append_sep hx_no, List.filter_cons, hx_ne]
      exact congrArg (x :: ·) hrec

theorem joinAmp_isEmpty_iff {segs : List Bytes} (hne : ∀ s ∈ segs, !s.isEmpty = true) :
    (joinAmp segs).isEmpty = true ↔ segs = [] := by
  cases segs with
  | nil => simp [joinAmp]
  | cons x xs =>
    cases xs with
    | nil =>
      have hx := hne x List.mem_cons_self
      simp only [joinAmp, List.cons_ne_nil, iff_false]
      intro h; simp [h] at hx
    | cons y ys =>
      simp [joinAmp]

/-! ## 4. Query Theorems (Transparent, Discard, Order, Confinement, Uniqueness, Idempotence) -/

/-- Mode 1 (`Preserve`) keeps the raw query byte-for-byte, including bare `?`. -/
theorem transparent_identity (q : Option Bytes) :
    transformQuery .preserve q = some q := rfl

/-- Mode 2 (`Discard and assign`) ignores the incoming query completely. -/
theorem discard_ignores_input (set : List (Bytes × Bytes)) (q₁ q₂ : Option Bytes) :
    transformQuery (.edit (.only []) set) q₁ = transformQuery (.edit (.only []) set) q₂ := rfl

/-- Retained fields appear verbatim in their original order as a sublist of `splitAmp q`. -/
theorem retainList_sublist {sel : Selection} {assigned : List Bytes}
    {xs kept : List Bytes} (h : retainList sel assigned xs = some kept) :
    kept.Sublist xs := by
  induction xs generalizing kept with
  | nil =>
    simp [retainList] at h; subst h; exact List.Sublist.slnil
  | cons raw rest ih =>
    unfold retainList at h
    cases hne : (fieldName raw).isEmpty with
    | true => simp [hne] at h
    | false =>
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
      cases hd : decodeOne (fieldName raw) with
      | none => simp [hd] at h
      | some dk =>
        cases ht : retainList sel assigned rest with
        | none => simp [hd, ht] at h
        | some tail =>
          simp only [hd, ht, Option.bind_some] at h
          cases hkeep : (sel.selects dk && !assigned.contains dk) with
          | true =>
            simp only [hkeep, ↓reduceIte, Option.some.injEq] at h
            subst h; exact List.Sublist.cons_cons raw (ih ht)
          | false =>
            simp only [hkeep, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h; exact List.Sublist.cons raw (ih ht)

theorem ordered_byte_preservation {sel : Selection} {assigned : List Bytes}
    {q : Bytes} {kept : List Bytes} (h : retainFields sel assigned q = some kept) :
    kept.Sublist (splitAmp q) :=
  retainList_sublist h

/-- Every retained field has a valid nonempty decoded name that passes `sel` and is not in `assigned`. -/
theorem retainList_mem {sel : Selection} {assigned : List Bytes}
    {xs kept : List Bytes} (h : retainList sel assigned xs = some kept) :
    ∀ raw ∈ kept, (fieldName raw).isEmpty = false ∧
      ∃ dk, decodeOne (fieldName raw) = some dk ∧ sel.selects dk = true ∧ dk ∉ assigned := by
  induction xs generalizing kept with
  | nil => simp [retainList] at h; subst h; simp
  | cons raw rest ih =>
    unfold retainList at h
    cases hne : (fieldName raw).isEmpty with
    | true => simp [hne] at h
    | false =>
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
      cases hd : decodeOne (fieldName raw) with
      | none => simp [hd] at h
      | some dk =>
        cases ht : retainList sel assigned rest with
        | none => simp [hd, ht] at h
        | some tail =>
          simp only [hd, ht, Option.bind_some] at h
          cases hkeep : (sel.selects dk && !assigned.contains dk) with
          | true =>
            simp only [hkeep, ↓reduceIte, Option.some.injEq] at h
            subst h
            intro r hr
            simp only [Bool.and_eq_true, Bool.not_eq_true', contains_eq_false_iff_not_mem] at hkeep
            rcases List.mem_cons.mp hr with rfl | htail
            · exact ⟨hne, dk, hd, hkeep.1, hkeep.2⟩
            · exact ih ht r htail
          | false =>
            simp only [hkeep, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h; exact ih ht

theorem query_confinement {sel : Selection} {assigned : List Bytes}
    {q : Bytes} {kept : List Bytes} (h : retainFields sel assigned q = some kept) :
    ∀ raw ∈ kept, ∃ dk, decodeOne (fieldName raw) = some dk ∧
      sel.selects dk = true ∧ dk ∉ assigned := fun raw hraw =>
  (retainList_mem h raw hraw).2

private theorem retainList_idempotent_kept {sel : Selection} {assigned : List Bytes}
    {kept : List Bytes}
    (hkept : ∀ raw ∈ kept, (fieldName raw).isEmpty = false ∧
      ∃ dk, decodeOne (fieldName raw) = some dk ∧ sel.selects dk = true ∧ dk ∉ assigned) :
    retainList sel assigned kept = some kept := by
  induction kept with
  | nil => rfl
  | cons raw rest ih =>
    obtain ⟨hne, dk, hd, hsel, hnot⟩ := hkept raw List.mem_cons_self
    have hrec := ih (fun r hr => hkept r (List.mem_cons_of_mem raw hr))
    have hcont : assigned.contains dk = false := contains_eq_false_iff_not_mem.mpr hnot
    unfold retainList
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hd, hrec, Option.bind_eq_bind,
      Option.bind_some, hsel, hcont, Bool.not_false, Bool.and_true]

private theorem retainList_drops_assignments {sel : Selection} {set : List (Bytes × Bytes)}
    (hwf : ∀ kv ∈ set, validQueryName kv.1 = true) :
    retainList sel (set.map Prod.fst) (encodeAssignments set) = some [] := by
  suffices ∀ sub : List (Bytes × Bytes), (∀ kv ∈ sub, kv ∈ set) →
      retainList sel (set.map Prod.fst) (encodeAssignments sub) = some [] from
    this set (fun _ h => h)
  intro sub hsub
  induction sub with
  | nil => rfl
  | cons kv rest ih =>
    have hmem : kv ∈ set := hsub kv List.mem_cons_self
    have hvk : validQueryName kv.1 = true := hwf kv hmem
    have hfn : fieldName (encodeAssignment kv) = kv.1 := fieldName_encodeAssignment hvk
    simp only [validQueryName, Bool.and_eq_true] at hvk
    have hne : kv.1.isEmpty = false := by cases h0 : kv.1.isEmpty <;> simp_all
    have hdec : decodeOne kv.1 = some kv.1 := decodeOne_unreserved hvk.2
    have hin : (set.map Prod.fst).contains kv.1 = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨kv, hmem, rfl⟩)
    have hrec := ih (fun x hx => hsub x (List.mem_cons_of_mem kv hx))
    unfold encodeAssignments at hrec ⊢
    simp only [List.map_cons]
    unfold retainList
    simp only [hfn, hne, Bool.false_eq_true, ↓reduceIte, hdec, Option.bind_eq_bind,
      Option.bind_some, hrec, hin, Bool.not_true, Bool.and_false]

private theorem retainList_append {sel : Selection} {assigned : List Bytes}
    {xs ys kx ky : List Bytes}
    (hx : retainList sel assigned xs = some kx)
    (hy : retainList sel assigned ys = some ky) :
    retainList sel assigned (xs ++ ys) = some (kx ++ ky) := by
  induction xs generalizing kx with
  | nil => simp [retainList] at hx; subst hx; exact hy
  | cons raw rest ih =>
    simp only [List.cons_append]
    unfold retainList at hx ⊢
    cases hne : (fieldName raw).isEmpty with
    | true => simp [hne] at hx
    | false =>
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at hx ⊢
      cases hd : decodeOne (fieldName raw) with
      | none => simp [hd] at hx
      | some dk =>
        cases ht : retainList sel assigned rest with
        | none => simp [hd, ht] at hx
        | some tail =>
          simp only [hd, ht, Option.bind_some] at hx
          have hrec := ih ht
          simp only [hrec, Option.bind_some]
          cases hc : (sel.selects dk && !assigned.contains dk) with
          | true =>
            simp only [hc, ↓reduceIte, Option.some.injEq] at hx ⊢
            subst hx; rfl
          | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hx ⊢
            subst hx; rfl

/-- Every assigned key appears in `encodeAssignments set` once in `set` order and
    never collides with any retained field. -/
theorem query_unique_assignment {sel : Selection} {set : List (Bytes × Bytes)}
    (hwf : QueryPlan.wellFormed (.edit sel set))
    {q : Bytes} {kept : List Bytes}
    (hkept : retainFields sel (set.map Prod.fst) q = some kept) :
    splitAmp (joinAmp (kept ++ encodeAssignments set)) = kept ++ encodeAssignments set ∧
    (∀ raw ∈ kept, ∀ kv ∈ set, decodeOne (fieldName raw) ≠ some kv.1) ∧
    (encodeAssignments set).map fieldName = set.map Prod.fst ∧
    ((encodeAssignments set).map fieldName).Nodup := by
  obtain ⟨hkeys, hnodup, _, _, _⟩ := hwf
  have hsub := ordered_byte_preservation hkept
  have hne : ∀ s ∈ kept ++ encodeAssignments set, !s.isEmpty = true := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact splitAmp_nonempty q s (hsub.subset h)
    · obtain ⟨kv, _, rfl⟩ := List.mem_map.mp h
      exact encodeAssignment_nonempty
  have hno : ∀ s ∈ kept ++ encodeAssignments set, (38 : UInt8) ∉ s := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact splitAmp_no_amp q s (hsub.subset h)
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp h
      exact encodeAssignment_no_amp (hkeys kv hkv)
  have hmap : (encodeAssignments set).map fieldName = set.map Prod.fst := by
    unfold encodeAssignments
    rw [List.map_map]
    exact List.map_congr_left fun kv hkv => by
      simp [Function.comp, fieldName_encodeAssignment (hkeys kv hkv)]
  refine ⟨splitAmp_joinAmp hne hno, ?_, hmap, by rw [hmap]; exact hnodup⟩
  intro raw hraw kv hkv hdec
  obtain ⟨dk, hdk, _, hnot⟩ := query_confinement hkept raw hraw
  rw [hdk] at hdec
  cases hdec
  exact hnot (List.mem_map.mpr ⟨kv, hkv, rfl⟩)

private theorem select_step_idempotent {sel : Selection} {set : List (Bytes × Bytes)}
    (hkeys : ∀ kv ∈ set, validQueryName kv.1 = true)
    {input out : Option Bytes}
    (h : (do
      let kept ← retainFields sel (set.map Prod.fst) (input.getD [])
      let res := joinAmp (kept ++ encodeAssignments set)
      return if res.isEmpty then none else some res) = some out) :
    (do
      let kept ← retainFields sel (set.map Prod.fst) (out.getD [])
      let res := joinAmp (kept ++ encodeAssignments set)
      return if res.isEmpty then none else some res) = some out := by
  simp only [Option.bind_eq_bind, pure] at h ⊢
  cases hk : retainFields sel (set.map Prod.fst) (input.getD []) with
  | none => simp [hk] at h
  | some kept =>
    simp only [hk, Option.bind_some, Option.some.injEq] at h
    have hsub := ordered_byte_preservation hk
    have hne : ∀ s ∈ kept ++ encodeAssignments set, !s.isEmpty = true := by
      intro s hs
      rcases List.mem_append.mp hs with hm | hm
      · exact splitAmp_nonempty _ s (hsub.subset hm)
      · obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hm; exact encodeAssignment_nonempty
    have hno : ∀ s ∈ kept ++ encodeAssignments set, (38 : UInt8) ∉ s := by
      intro s hs
      rcases List.mem_append.mp hs with hm | hm
      · exact splitAmp_no_amp _ s (hsub.subset hm)
      · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hm; exact encodeAssignment_no_amp (hkeys kv hkv)
    cases hemp : (joinAmp (kept ++ encodeAssignments set)).isEmpty with
    | true =>
      have hnil : kept ++ encodeAssignments set = [] := (joinAmp_isEmpty_iff hne).mp hemp
      have hkept_nil : kept = [] := (List.append_eq_nil_iff.mp hnil).1
      have hset_nil : set = [] := by
        have := (List.append_eq_nil_iff.mp hnil).2
        cases set with | nil => rfl | cons _ _ => simp [encodeAssignments] at this
      simp only [hemp, ↓reduceIte] at h
      subst h hkept_nil hset_nil
      simp only [Option.getD_none, retainFields, splitAmp_nil, retainList,
        Option.bind_some, encodeAssignments, List.map_nil, List.append_nil, joinAmp,
        List.isEmpty_nil, ↓reduceIte]
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      subst h
      have hret : retainFields sel (set.map Prod.fst)
          (joinAmp (kept ++ encodeAssignments set)) = some kept := by
        unfold retainFields
        rw [splitAmp_joinAmp hne hno]
        simpa using retainList_append
          (retainList_idempotent_kept (retainList_mem hk))
          (retainList_drops_assignments hkeys)
      simp only [Option.getD_some, hret, Option.bind_some, hemp, Bool.false_eq_true, ↓reduceIte]

/-- Edited-query idempotence: for any well-formed query plan with fixed values and
    any accepted input, transforming the resulting query a second time yields the
    exact same bytes. -/
theorem edited_query_idempotent {plan : QueryPlan} (hwf : plan.wellFormed)
    {input out : Option Bytes} (h : transformQuery plan input = some out) :
    transformQuery plan out = some out := by
  cases plan with
  | preserve => rfl
  | edit sel set =>
    obtain ⟨hkeys, _, _, _, _⟩ := hwf
    cases sel with
    | only names =>
      cases names with
      | nil => exact h
      | cons n ns => exact select_step_idempotent hkeys h
    | all => exact select_step_idempotent hkeys h
    | except names => exact select_step_idempotent hkeys h

/-! ## 5. Header Confinement, Uniqueness, Origin Guard & Idempotence -/

private theorem eqLower_refl (a : Bytes) : eqLower a a = true := by
  simp [eqLower]

private theorem eqLower_symm {a b : Bytes} : eqLower a b = eqLower b a := by
  unfold eqLower
  by_cases h : a.map asciiLower = b.map asciiLower
  · simp [h]
  · have h' : b.map asciiLower ≠ a.map asciiLower := fun e => h e.symm
    have h1 : (a.map asciiLower == b.map asciiLower) = false := beq_eq_false_iff_ne.mpr h
    have h2 : (b.map asciiLower == a.map asciiLower) = false := beq_eq_false_iff_ne.mpr h'
    rw [h1, h2]

private theorem classifyHeader_of_eqLower {a b : Bytes}
    (heq : eqLower a b = true) (ha : isHeaderToken a = true) (hb : isHeaderToken b = true) :
    classifyHeader a = classifyHeader b := by
  have hlo : a.map asciiLower = b.map asciiLower := beq_iff_eq.mp heq
  simp [classifyHeader, ha, hb, hlo]

private theorem asciiLower_toNat (b : UInt8) :
    (asciiLower b).toNat = if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b.toNat + 32 else b.toNat := by
  have hb : b.toNat < 256 := b.toNat_lt
  unfold asciiLower
  by_cases h : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · have hcond : (65 ≤ b && b ≤ 90) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
      exact h
    simp only [hcond, ↓reduceIte, h, and_self, UInt8.toNat_add]
    have : (32 : UInt8).toNat = 32 := rfl
    omega
  · have hcond : (65 ≤ b && b ≤ 90) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le]
      exact h
    simp [hcond, h]

private theorem isHeaderTokenByte_iff (b : UInt8) :
    isHeaderTokenByte b = true ↔
      (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨
      (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ b.toNat = 45 := by
  unfold isHeaderTokenByte
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt8.le_iff_toNat_le, ← UInt8.toNat_inj]
  have h45 : (45 : UInt8).toNat = 45 := rfl
  have h48 : (48 : UInt8).toNat = 48 := rfl
  have h57 : (57 : UInt8).toNat = 57 := rfl
  have h65 : (65 : UInt8).toNat = 65 := rfl
  have h90 : (90 : UInt8).toNat = 90 := rfl
  have h97 : (97 : UInt8).toNat = 97 := rfl
  have h122 : (122 : UInt8).toNat = 122 := rfl
  rw [h45, h48, h57, h65, h90, h97, h122]
  omega

private theorem isHeaderTokenByte_of_asciiLower {x y : UInt8}
    (hmap : asciiLower x = asciiLower y) (hy : isHeaderTokenByte y = true) :
    isHeaderTokenByte x = true := by
  have hn := congrArg UInt8.toNat hmap
  rw [asciiLower_toNat, asciiLower_toNat] at hn
  rw [isHeaderTokenByte_iff] at hy ⊢
  split at hn <;> split at hn <;> omega

private theorem not_eqLower_of_reserved {a b : Bytes}
    (ha : classifyHeader a = .reserved) (hb : classifyHeader b ≠ .reserved) :
    eqLower a b = false := by
  cases h : eqLower a b with
  | false => rfl
  | true =>
    exfalso
    have htb : isHeaderToken b = true := by
      cases ht : isHeaderToken b with
      | true => rfl
      | false => exfalso; exact hb (by simp [classifyHeader, ht])
    have hlo : a.map asciiLower = b.map asciiLower := beq_iff_eq.mp h
    have hta : isHeaderToken a = true := by
      unfold isHeaderToken at htb ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true] at htb ⊢
      have hlen : a.length = b.length := by
        have := congrArg List.length hlo; simpa using this
      refine ⟨by intro he; subst he; simp at hlen; exact htb.1 (List.eq_nil_of_length_eq_zero hlen.symm), ?_⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi' : i < b.length := hlen ▸ hi
      have hbx : isHeaderTokenByte b[i] = true := htb.2 b[i] (List.getElem_mem hi')
      have hmap : asciiLower a[i] = asciiLower b[i] := by
        have hget := congrArg (fun l => l[i]?) hlo
        simp [hi, hi'] at hget
        exact hget
      exact isHeaderTokenByte_of_asciiLower hmap hbx
    rw [classifyHeader_of_eqLower h hta htb] at ha
    exact hb ha

private theorem origin_is_reserved : classifyHeader (Path.bytes "origin") = .reserved := by
  decide

/-- Confinement: no reserved header (other than `Origin` when `p.origin` is set) is ever
    removed, modified, or newly injected by `applyHeaders`. -/
theorem header_confinement {p : HeaderPlan} (hwf : p.wellFormed)
    (sanitized : List (Bytes × Bytes)) :
    (∀ kv ∈ p.set, classifyHeader kv.1 ≠ .reserved) ∧
    (∀ kv ∈ sanitized, classifyHeader kv.1 = .reserved →
      eqLower kv.1 (Path.bytes "origin") = false → kv ∈ applyHeaders p sanitized) := by
  obtain ⟨hrem, _, hset, _, _, _⟩ := hwf
  refine ⟨fun kv hkv => by rcases (hset kv hkv).1 with h | h <;> simp [h], ?_⟩
  intro kv hmem hres hnotorig
  unfold applyHeaders
  apply List.mem_append_left
  have hkeep : (!(p.remove.any (eqLower kv.1) || p.set.any (fun a => eqLower kv.1 a.1))) = true := by
    have h1 : p.remove.any (eqLower kv.1) = false :=
      List.any_eq_false.mpr fun r hr => by simp [not_eqLower_of_reserved hres (hrem r hr)]
    have h2 : p.set.any (fun a => eqLower kv.1 a.1) = false :=
      List.any_eq_false.mpr fun a ha => by
        have ha' : classifyHeader a.1 ≠ .reserved := by
          rcases (hset a ha).1 with h | h <;> simp [h]
        simp [not_eqLower_of_reserved hres ha']
    simp [h1, h2]
  have hdrop : kv ∈ sanitized.filter (fun kv =>
      !(p.remove.any (eqLower kv.1) || p.set.any (fun a => eqLower kv.1 a.1))) :=
    List.mem_filter.mpr ⟨hmem, hkeep⟩
  cases hpo : p.origin with
  | none => exact hdrop
  | some ov => exact List.mem_map.mpr ⟨kv, hdrop, by simp [hnotorig]⟩

/-- Removal completeness: no header listed in `p.remove` remains after `applyHeaders`. -/
theorem header_removed_absent {p : HeaderPlan} (hwf : p.wellFormed)
    (sanitized : List (Bytes × Bytes)) :
    ∀ r ∈ p.remove, ∀ kv ∈ applyHeaders p sanitized, eqLower kv.1 r = false := by
  obtain ⟨_, _, _, _, hdisj, _⟩ := hwf
  intro r hr kv hkv
  unfold applyHeaders at hkv
  rcases List.mem_append.mp hkv with hleft | hright
  · cases hpo : p.origin with
    | none =>
      simp only [hpo] at hleft
      have hf := (List.mem_filter.mp hleft).2
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false] at hf
      simpa using hf.1 r hr
    | some ov =>
      simp only [hpo, List.mem_map] at hleft
      obtain ⟨kv0, hkv0, hmap⟩ := hleft
      have hf := (List.mem_filter.mp hkv0).2
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false] at hf
      have hkey : kv.1 = kv0.1 := by split at hmap <;> rw [← hmap]
      rw [hkey]
      simpa using hf.1 r hr
  · rw [eqLower_symm]; exact hdisj r hr kv hright

/-- Unique assignment: every `(k, v) ∈ p.set` appears in `applyHeaders p sanitized`, and
    every header matching `k` case-insensitively has value `v` (uniquely). -/
theorem header_unique_assignment {p : HeaderPlan} (hwf : p.wellFormed)
    (sanitized : List (Bytes × Bytes)) :
    ∀ kv ∈ p.set, kv ∈ applyHeaders p sanitized ∧
      ∀ out ∈ applyHeaders p sanitized, eqLower out.1 kv.1 = true → out = kv := by
  obtain ⟨_, _, _, hnodup, _, _⟩ := hwf
  intro kv hkv
  refine ⟨List.mem_append_right _ hkv, ?_⟩
  intro out hout heq
  unfold applyHeaders at hout
  rcases List.mem_append.mp hout with hleft | hright
  · exfalso
    have hkey : ∃ kv0 ∈ sanitized.filter (fun x =>
        !(p.remove.any (eqLower x.1) || p.set.any (fun a => eqLower x.1 a.1))),
        out.1 = kv0.1 := by
      cases hpo : p.origin with
      | none => simp only [hpo] at hleft; exact ⟨out, hleft, rfl⟩
      | some ov =>
        simp only [hpo, List.mem_map] at hleft
        obtain ⟨kv0, hkv0, hmap⟩ := hleft
        exact ⟨kv0, hkv0, by split at hmap <;> rw [← hmap]⟩
    obtain ⟨kv0, hkv0, hkey⟩ := hkey
    have hf := (List.mem_filter.mp hkv0).2
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false] at hf
    have hfalse := hf.2 kv hkv
    rw [← hkey] at hfalse
    simp [heq] at hfalse
  · exact nodup_map_inj hnodup out hright kv hkv (beq_iff_eq.mp heq)

/-- Origin guard: `applyHeaders` never fabricates an `Origin` header when none was present. -/
theorem header_origin_no_fabricate {p : HeaderPlan} (hwf : p.wellFormed)
    (sanitized : List (Bytes × Bytes))
    (hno : ∀ kv ∈ sanitized, eqLower kv.1 (Path.bytes "origin") = false) :
    ∀ kv ∈ applyHeaders p sanitized, eqLower kv.1 (Path.bytes "origin") = false := by
  obtain ⟨_, _, hset, _, _, _⟩ := hwf
  intro kv hkv
  unfold applyHeaders at hkv
  rcases List.mem_append.mp hkv with hleft | hright
  · cases hpo : p.origin with
    | none =>
      simp only [hpo] at hleft
      exact hno kv (List.mem_filter.mp hleft).1
    | some ov =>
      simp only [hpo, List.mem_map] at hleft
      obtain ⟨kv0, hkv0, hmap⟩ := hleft
      have h0 := hno kv0 (List.mem_filter.mp hkv0).1
      simp [h0] at hmap
      subst hmap; exact h0
  · have hnotres : classifyHeader kv.1 ≠ .reserved := by
      rcases (hset kv hright).1 with h | h <;> simp [h]
    rw [eqLower_symm]
    exact not_eqLower_of_reserved origin_is_reserved hnotres

/-- Header idempotence: applying `applyHeaders p` twice produces the exact same header list. -/
theorem header_idempotent {p : HeaderPlan} (_hwf : p.wellFormed)
    (sanitized : List (Bytes × Bytes)) :
    applyHeaders p (applyHeaders p sanitized) = applyHeaders p sanitized := by
  let keepPred : Bytes × Bytes → Bool := fun kv =>
    !(p.remove.any (eqLower kv.1) || p.set.any (fun a => eqLower kv.1 a.1))
  let replOrigin : Option Bytes → List (Bytes × Bytes) → List (Bytes × Bytes) := fun o xs =>
    match o with
    | none => xs
    | some ov => xs.map fun kv =>
      if eqLower kv.1 (Path.bytes "origin") then (kv.1, ov) else kv
  have happly : ∀ xs, applyHeaders p xs = replOrigin p.origin (xs.filter keepPred) ++ p.set :=
    fun _ => rfl
  let withOrigin := replOrigin p.origin (sanitized.filter keepPred)
  have hkeep_wo : withOrigin.filter keepPred = withOrigin := by
    apply List.filter_eq_self.mpr
    intro kv hkv
    cases hpo : p.origin with
    | none =>
      simp only [withOrigin, replOrigin, hpo] at hkv
      exact (List.mem_filter.mp hkv).2
    | some ov =>
      simp only [withOrigin, replOrigin, hpo, List.mem_map] at hkv
      obtain ⟨kv0, hkv0, hmap⟩ := hkv
      have hkey : kv.1 = kv0.1 := by
        cases h0 : eqLower kv0.1 (Path.bytes "origin") <;> simp [h0] at hmap <;> rw [← hmap]
      have hk0 := (List.mem_filter.mp hkv0).2
      simpa [keepPred, hkey] using hk0
  have hdrop_set : p.set.filter keepPred = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro kv hkv
    have hany : p.set.any (fun a => eqLower kv.1 a.1) = true :=
      List.any_eq_true.mpr ⟨kv, hkv, eqLower_refl kv.1⟩
    simp [keepPred, hany]
  have hwo_origin : replOrigin p.origin withOrigin = withOrigin := by
    cases hpo : p.origin with
    | none => rfl
    | some ov =>
      simp only [withOrigin, replOrigin, hpo, List.map_map]
      apply List.map_congr_left
      intro kv _
      simp only [Function.comp]
      cases h0 : eqLower kv.1 (Path.bytes "origin") <;> simp [h0]
  rw [happly, happly]
  change replOrigin p.origin ((withOrigin ++ p.set).filter keepPred) ++ p.set = withOrigin ++ p.set
  rw [List.filter_append, hkeep_wo, hdrop_set, List.append_nil, hwo_origin]

/-! ## 6. Two-Stage Retry Equivalence & Non-Interference with Routing / Authorization -/

/-- Immutable, credential-free base prepared once during authorized dispatch
    (`src/proxy/request.rs::dispatch`) from the original canonical request and
    capture spans. Never mutated across upstream failover attempts. -/
structure PreparedRequest where
  newPath : Bytes
  rawQuery : Option Bytes
  sanitizedOrig : List (Bytes × Bytes)
  deriving DecidableEq, Repr

/-- Stage 1 (once per authorized request): expand the upstream path against the
    original canonical path and capture spans, pairing it with the immutable raw
    query and sanitized original headers. -/
def prepareRequest (expandPath : Bytes → Spec.Spans → Option Bytes)
    (canonPath : Bytes) (spans : Spec.Spans) (rawQuery : Option Bytes)
    (sanitizedOrig : List (Bytes × Bytes)) : Option PreparedRequest := do
  let newPath ← expandPath canonPath spans
  return ⟨newPath, rawQuery, sanitizedOrig⟩

/-- Observable wire output of one upstream attempt: `(target, headers)`. -/
abbrev AttemptWire := Bytes × List (Bytes × Bytes)

/-- Stage 2 (one upstream attempt inside `upstream_request_filter`): starts from
    `base.sanitizedOrig` and rebuilds the upstream target and managed headers
    strictly from `(plan, base)`. -/
def runAttempt (plan : RewritePlan) (base : PreparedRequest) : Option AttemptWire :=
  transformProxy plan base.newPath base.rawQuery base.sanitizedOrig

/-- Sequence of `k + 1` upstream connection attempts (e.g. `k` refused endpoints
    followed by attempt `k`), carrying forward any failed attempt's emitted wire
    state while each attempt rebuilds strictly from the immutable `(plan, base)`. -/
def retryTrace (plan : RewritePlan) (base : PreparedRequest) :
    Nat → Option AttemptWire → Option AttemptWire
  | 0, _ => runAttempt plan base
  | k + 1, _ =>
    match runAttempt plan base with
    | none => none
    | some emitted => retryTrace plan base k (some emitted)

/-- Two-stage retry equivalence: for any path expander (including non-idempotent
    rewrites), fixed plan, and prepared request, every failover attempt `k`
    emits the exact same target and managed headers as a fresh attempt `0`,
    independent of any stale wire state from earlier failed attempts. -/
theorem retry_equivalence (expandPath : Bytes → Spec.Spans → Option Bytes)
    (plan : RewritePlan) (canonPath : Bytes) (spans : Spec.Spans)
    (rawQuery : Option Bytes) (sanitizedOrig : List (Bytes × Bytes))
    (base : PreparedRequest) (newPath : Bytes)
    (hprep : prepareRequest expandPath canonPath spans rawQuery sanitizedOrig = some base)
    (hexp : expandPath canonPath spans = some newPath)
    (k : Nat) (prior : Option AttemptWire) :
    retryTrace plan base k prior = transformProxy plan newPath rawQuery sanitizedOrig := by
  have hbase : base = ⟨newPath, rawQuery, sanitizedOrig⟩ := by
    unfold prepareRequest at hprep
    simp only [hexp, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at hprep
    exact hprep.symm
  subst hbase
  induction k generalizing prior with
  | zero => rfl
  | succ n ih =>
    unfold retryTrace
    cases hrun : runAttempt plan ⟨newPath, rawQuery, sanitizedOrig⟩ with
    | none => exact hrun.symm
    | some emitted => exact ih (some emitted)

/-- Regression witness on a non-idempotent path rewrite (`p ↦ "/v2" ++ p`):
    re-applying the path rewrite to attempt 0's output would produce
    `"/v2/v2/items"`, whereas two-stage `prepareRequest` + `retryTrace` emits
    `"/v2/items"` identically on every failover attempt `k`. -/
theorem retry_non_idempotent (k : Nat) :
    let expand : Bytes → Spec.Spans → Option Bytes := fun p _ => some (Path.bytes "/v2" ++ p)
    let plan : RewritePlan := ⟨true, .preserve, ⟨[], [], none⟩⟩
    ∃ base,
      prepareRequest expand (Path.bytes "/items") [] none [] = some base ∧
      retryTrace plan base k none = some (Path.bytes "/v2/items", []) ∧
      expand base.newPath [] ≠ some base.newPath := by
  refine ⟨⟨Path.bytes "/v2/items", none, []⟩, rfl, ?_, by decide⟩
  rw [retry_equivalence (fun p _ => some (Path.bytes "/v2" ++ p))
        ⟨true, .preserve, ⟨[], [], none⟩⟩ (Path.bytes "/items") [] none []
        ⟨Path.bytes "/v2/items", none, []⟩ (Path.bytes "/v2/items") rfl rfl k none]
  decide

/-- Map an action payload over `Spec.Outcome` without touching `Spec/Dispatch.lean`. -/
def mapOutcome {n : Nat} {α β : Type} (f : α → β) : Spec.Outcome n α → Spec.Outcome n β
  | .invalidPath => .invalidPath
  | .miss => .miss
  | .invalidCaptures i => .invalidCaptures i
  | .blocked i => .blocked i
  | .refused i d => .refused i d
  | .permit i a s => .permit i (f a) s

/-- Request pipeline with post-authorization transformation: only `.permit` with an
    `Option RewritePlan` proxy payload can enter `transformProxy`. -/
def runPipeline {n m : Nat} {α : Type}
    (site : Spec.Site n m α) (ctx : Spec.Context n m) (rawPath : Bytes)
    (rawQuery : Option Bytes) (sanitized : List (Bytes × Bytes))
    (extractProxy : α → Option RewritePlan)
    (expandPath : α → Bytes → Spec.Spans → Option Bytes) :
    Option (Spec.Outcome n α × Option (Bytes × List (Bytes × Bytes))) :=
  let out := Spec.decidePath site ctx rawPath
  match out with
  | .permit _ action spans =>
    match extractProxy action with
    | none => some (out, none)
    | some plan =>
      match Path.canon rawPath with
      | none => none
      | some cpath => do
        let newPath ← expandPath action cpath spans
        let tx ← transformProxy plan newPath rawQuery sanitized
        return (out, some tx)
  | other => some (other, none)

/-- Non-interference: denied, unauthenticated, blocked, invalid, or missed requests
    never enter `transformProxy`. -/
theorem denied_never_transforms {n m : Nat} {α : Type}
    (site : Spec.Site n m α) (ctx : Spec.Context n m) (rawPath : Bytes)
    (rawQuery : Option Bytes) (sanitized : List (Bytes × Bytes))
    (extractProxy : α → Option RewritePlan)
    (expandPath : α → Bytes → Spec.Spans → Option Bytes)
    (hnot : ∀ i a s, Spec.decidePath site ctx rawPath ≠ .permit i a s) :
    runPipeline site ctx rawPath rawQuery sanitized extractProxy expandPath =
      some (Spec.decidePath site ctx rawPath, none) := by
  unfold runPipeline
  cases hd : Spec.decidePath site ctx rawPath with
  | permit i a s => exact absurd hd (hnot i a s)
  | invalidPath | miss | invalidCaptures _ | blocked _ | refused _ _ => rfl

/-- Changing the action payload (e.g. query/header rewrite plan) without changing
    routing rules or policies leaves the winning route, spans, and authorization
    outcome identical. -/
theorem non_interference_action {n m : Nat} {α β : Type}
    (s1 : Spec.Site n m α) (s2 : Spec.Site n m β)
    (f : α → β)
    (hrule : ∀ i, (s1.routes i).rule = (s2.routes i).rule)
    (hacc : ∀ i, (s1.routes i).access = (s2.routes i).access)
    (hpol : s1.policies = s2.policies)
    (hact : ∀ i, f (s1.routes i).action = (s2.routes i).action)
    (ctx : Spec.Context n m) (rawPath : Bytes) :
    mapOutcome f (Spec.decidePath s1 ctx rawPath) = Spec.decidePath s2 ctx rawPath := by
  have hrules : s1.rules = s2.rules := funext hrule
  unfold Spec.decidePath
  cases Path.canon rawPath with
  | none => rfl
  | some cpath =>
    rw [hrules]
    unfold Spec.dispatch
    cases hsel : Spec.Routing.select s2.rules cpath with
    | miss => simp [hsel, mapOutcome]
    | invalid i => simp [hsel, mapOutcome]
    | hit i spans =>
      simp only [hsel]
      cases hg : ctx.guards i with
      | false => simp [mapOutcome]
      | true =>
        simp only [↓reduceIte]
        have hchk : Spec.checkAccess s1 ctx Spec.namedDecision i =
            Spec.checkAccess s2 ctx Spec.namedDecision i := by
          unfold Spec.checkAccess
          rw [hacc i, hpol]
        rw [hchk]
        by_cases hall : Spec.checkAccess s2 ctx Spec.namedDecision i = .allowed
        · simp [hall, mapOutcome, hact i]
        · simp [hall, mapOutcome]

end GateStudy.Proof.Transform
