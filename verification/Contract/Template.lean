/-!
# Independent Specification of `$`-Template Interpolation (Step 6b-i)

Pure, Rust-independent specification of Gate's capture-group replacement syntax
(`$1`, `${1}`, `$name`, `${name}`, `$$`), matching `regex::Captures::expand`.

Proves structural invariants (`groups_nodup`, `groups_lt`, `piece_slots_lt`,
`no_dollar_groups`, and `groups_eq_dedup`) independently of Rust extraction.
`verification/aeneas/Shared/TemplateProof.lean` connects the Aeneas-extracted
`gate_codegen::interpolate::parse` to `parseBytes`.
-/

namespace GateStudy.Contract.Template

inductive RawPiece where
  | text (bs : List UInt8)
  | group (slot : Nat)
  deriving DecidableEq, Repr

structure RawTemplate where
  pieces : List RawPiece
  groups : List Nat
  deriving DecidableEq, Repr

def isDigit (b : UInt8) : Bool :=
  decide (48 ≤ b ∧ b ≤ 57)

def isCapLetter (b : UInt8) : Bool :=
  isDigit b || decide (97 ≤ b ∧ b ≤ 122) || decide (65 ≤ b ∧ b ≤ 90) || b == 95

def parseDigits : List UInt8 → Nat → Option Nat
  | [], acc => some acc
  | b :: bs, acc =>
    if isDigit b then parseDigits bs (acc * 10 + (b.toNat - 48))
    else none

/-- Matches Rust's `usize::from_str` syntax (`^\+?[0-9]+$`) over unbounded `Nat`. -/
def parseDecimal : List UInt8 → Option Nat
  | [] => none
  | b :: bs =>
    if b == 43 then
      match bs with
      | [] => none
      | c :: cs => parseDigits (c :: cs) 0
    else
      parseDigits (b :: bs) 0

def findCloseBrace : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if b == 125 then some ([], rest)
    else (findCloseBrace rest).map fun (cap, after) => (b :: cap, after)

/-- Parse a capture reference immediately following a literal `$`. -/
def findRef : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if b == 123 then findCloseBrace rest
    else
      let xs := b :: rest
      let cap := xs.takeWhile isCapLetter
      if cap.isEmpty then none else some (cap, xs.dropWhile isCapLetter)

theorem findCloseBrace_lt {bs cap after : List UInt8}
    (h : findCloseBrace bs = some (cap, after)) : after.length < bs.length := by
  induction bs generalizing cap after with
  | nil => simp [findCloseBrace] at h
  | cons b rest ih =>
    unfold findCloseBrace at h
    by_cases hb : b == 125
    · simp [hb] at h
      obtain ⟨_, rfl⟩ := h
      simp
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      cases hm : findCloseBrace rest with
      | none => simp [hm] at h
      | some p =>
        simp [hm] at h
        obtain ⟨_, rfl⟩ := h
        have := ih hm
        simp; omega

theorem findRef_lt {bs cap after : List UInt8}
    (h : findRef bs = some (cap, after)) : after.length < bs.length := by
  cases bs with
  | nil => simp [findRef] at h
  | cons b rest =>
    unfold findRef at h
    by_cases hb : b == 123
    · simp only [hb, ↓reduceIte] at h
      have := findCloseBrace_lt h
      simp; omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · contradiction
      · rename_i hne_cap
        cases h
        have hne_list : ((b :: rest).takeWhile isCapLetter) ≠ [] := by
          intro heq; simp [heq] at hne_cap
        have hpos : 0 < ((b :: rest).takeWhile isCapLetter).length :=
          List.length_pos_iff.mpr hne_list
        have hsplit := List.takeWhile_append_dropWhile (p := isCapLetter) (l := b :: rest)
        have hlen := congrArg List.length hsplit
        rw [List.length_append] at hlen
        omega

def resolveRef (names : List (Option (List UInt8))) (cap : List UInt8) : Option Nat :=
  match parseDecimal cap with
  | some n => if n < names.length then some n else none
  | none => names.findIdx? (· == some cap)

theorem resolveRef_lt {names : List (Option (List UInt8))} {cap : List UInt8} {g : Nat}
    (h : resolveRef names cap = some g) : g < names.length := by
  unfold resolveRef at h
  cases hd : parseDecimal cap with
  | some n =>
    rw [hd] at h
    by_cases hlt : n < names.length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      omega
    · simp only [hlt, ↓reduceIte] at h
      contradiction
  | none =>
    rw [hd] at h
    exact (List.findIdx?_eq_some_iff_getElem.mp h).1

def internGroup (groups : List Nat) (g : Nat) : Nat × List Nat :=
  if g ∈ groups then (groups.idxOf g, groups)
  else (groups.length, groups ++ [g])

theorem internGroup_props {groups : List Nat} {g : Nat} (hnd : groups.Nodup) :
    let (slot, groups') := internGroup groups g
    groups'.Nodup ∧ slot < groups'.length ∧ groups'[slot]? = some g ∧
    (∀ x ∈ groups', x ∈ groups ∨ x = g) ∧ groups.length ≤ groups'.length := by
  unfold internGroup
  by_cases hmem : g ∈ groups
  · simp only [hmem, ↓reduceIte]
    have hlt := List.idxOf_lt_length_of_mem hmem
    refine ⟨hnd, hlt, ?_, fun x hx => Or.inl hx, Nat.le_refl _⟩
    rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]
  · simp only [hmem, ↓reduceIte]
    refine ⟨?_, by simp, ?_, ?_, by simp⟩
    · rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb eq
      simp at hb; subst hb; subst eq
      exact hmem ha
    · rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)

def flush (cur : List UInt8) (pieces : List RawPiece) : List RawPiece :=
  if cur.isEmpty then pieces else pieces ++ [.text cur]

/-- Core interpolation state machine on raw UTF-8 bytes. -/
def parseLoop (names : List (Option (List UInt8)))
    (bs cur : List UInt8) (groups : List Nat) (pieces : List RawPiece) : RawTemplate :=
  match bs with
  | [] => ⟨flush cur pieces, groups⟩
  | b :: rest =>
    if b != 36 then
      parseLoop names rest (cur ++ [b]) groups pieces
    else
      match rest with
      | [] => ⟨flush (cur ++ [36]) pieces, groups⟩
      | c :: more =>
        if c == 36 then
          parseLoop names more (cur ++ [36]) groups pieces
        else
          match h : findRef (c :: more) with
          | none =>
            parseLoop names (c :: more) (cur ++ [36]) groups pieces
          | some (cap, after) =>
            have _ : after.length < (b :: c :: more).length := by
              have := findRef_lt h; simp at *; omega
            match resolveRef names cap with
            | none =>
              parseLoop names after cur groups pieces
            | some g =>
              let (slot, groups') := internGroup groups g
              parseLoop names after [] groups' (flush cur pieces ++ [.group slot])
termination_by bs.length

def parseBytes (names : List (Option (List UInt8))) (bs : List UInt8) : RawTemplate :=
  parseLoop names bs [] [] []

def parseString (names : List (Option String)) (s : String) : RawTemplate :=
  parseBytes (names.map (Option.map fun n => n.toUTF8.toList)) s.toUTF8.toList

/-- Requested capture group indices for a route's optional replacement template.
    Matches `Contract.Pattern.groups` in `Contract/Compiler.lean`. -/
def requestedGroups (names : List (Option String)) : Option String → List Nat
  | none => []
  | some s => (parseString names s).groups

/-! ## Structural Invariants -/

private theorem flush_groups {cur : List UInt8} {pieces : List RawPiece} {slot : Nat}
    (h : RawPiece.group slot ∈ flush cur pieces) : RawPiece.group slot ∈ pieces := by
  unfold flush at h
  split at h
  · exact h
  · rcases List.mem_append.mp h with h1 | h2
    · exact h1
    · simp at h2

private theorem parseLoop_invariants (names : List (Option (List UInt8)))
    (bs cur : List UInt8) (groups : List Nat) (pieces : List RawPiece)
    (hnd : groups.Nodup)
    (hlt : ∀ g ∈ groups, g < names.length)
    (hsl : ∀ s, RawPiece.group s ∈ pieces → s < groups.length) :
    let out := parseLoop names bs cur groups pieces
    out.groups.Nodup ∧
    (∀ g ∈ out.groups, g < names.length) ∧
    (∀ s, RawPiece.group s ∈ out.pieces → s < out.groups.length) := by
  cases bs with
  | nil =>
    rw [parseLoop.eq_def]
    exact ⟨hnd, hlt, fun s hs => hsl s (flush_groups hs)⟩
  | cons b rest =>
    rw [parseLoop.eq_def]
    by_cases hdollar : b != 36
    · simp only [hdollar, ↓reduceIte]
      exact parseLoop_invariants names rest (cur ++ [b]) groups pieces hnd hlt hsl
    · simp only [hdollar, Bool.false_eq_true, ↓reduceIte]
      cases rest with
      | nil =>
        exact ⟨hnd, hlt, fun s hs => hsl s (flush_groups hs)⟩
      | cons c more =>
        by_cases hesc : c == 36
        · simp only [hesc, ↓reduceIte]
          exact parseLoop_invariants names more (cur ++ [36]) groups pieces hnd hlt hsl
        · simp only [hesc, Bool.false_eq_true, ↓reduceIte]
          cases href : findRef (c :: more) with
          | none =>
            simp only
            exact parseLoop_invariants names (c :: more) (cur ++ [36]) groups pieces hnd hlt hsl
          | some p =>
            rcases p with ⟨cap, after⟩
            have _ : after.length < (b :: c :: more).length := by
              have := findRef_lt href; simp at *; omega
            cases hres : resolveRef names cap with
            | none =>
              simp only [hres]
              exact parseLoop_invariants names after cur groups pieces hnd hlt hsl
            | some g =>
              simp only [hres]
              have hg_lt := resolveRef_lt hres
              have hprops := internGroup_props (groups := groups) (g := g) hnd
              rcases h : internGroup groups g with ⟨slot, groups'⟩
              rw [h] at hprops
              dsimp only at hprops ⊢
              obtain ⟨hnd', hslot_lt, _, hmem', hlen_le⟩ := hprops
              have hlt' : ∀ x ∈ groups', x < names.length := fun x hx =>
                match hmem' x hx with
                | Or.inl h1 => hlt x h1
                | Or.inr h2 => h2 ▸ hg_lt
              have hsl' : ∀ s, RawPiece.group s ∈ flush cur pieces ++ [.group slot] → s < groups'.length := by
                intro s hs
                rcases List.mem_append.mp hs with h1 | h2
                · exact Nat.lt_of_lt_of_le (hsl s (flush_groups h1)) hlen_le
                · simp at h2; subst h2; exact hslot_lt
              exact parseLoop_invariants names after [] groups' (flush cur pieces ++ [.group slot]) hnd' hlt' hsl'
termination_by bs.length

theorem groups_nodup (names : List (Option (List UInt8))) (bs : List UInt8) :
    (parseBytes names bs).groups.Nodup :=
  (parseLoop_invariants names bs [] [] [] List.nodup_nil (by simp) (by simp)).1

theorem groups_lt (names : List (Option (List UInt8))) (bs : List UInt8) :
    ∀ g ∈ (parseBytes names bs).groups, g < names.length :=
  (parseLoop_invariants names bs [] [] [] List.nodup_nil (by simp) (by simp)).2.1

theorem piece_slots_lt (names : List (Option (List UInt8))) (bs : List UInt8) :
    ∀ s, RawPiece.group s ∈ (parseBytes names bs).pieces → s < (parseBytes names bs).groups.length :=
  (parseLoop_invariants names bs [] [] [] List.nodup_nil (by simp) (by simp)).2.2

private theorem parseLoop_no_dollar (names : List (Option (List UInt8)))
    (bs cur : List UInt8) (groups : List Nat) (pieces : List RawPiece)
    (hno : (36 : UInt8) ∉ bs) :
    (parseLoop names bs cur groups pieces).groups = groups := by
  induction bs generalizing cur with
  | nil => simp [parseLoop.eq_def]
  | cons b rest ih =>
    have hne : b ≠ 36 := fun e => hno (e ▸ List.mem_cons_self)
    have hrest : (36 : UInt8) ∉ rest := fun h => hno (List.mem_cons_of_mem b h)
    have hcond : (b != 36) = true := by simpa using hne
    rw [parseLoop.eq_def]
    simp only [hcond, ↓reduceIte]
    exact ih (cur ++ [b]) hrest

/-- Justifies `template::compile`'s fast path skipping strings without `$`:
    the requested group list is empty whenever `$` does not occur. -/
theorem no_dollar_groups (names : List (Option (List UInt8))) (bs : List UInt8)
    (hno : (36 : UInt8) ∉ bs) :
    (parseBytes names bs).groups = [] :=
  parseLoop_no_dollar names bs [] [] [] hno

/-- Raw sequence of resolved valid capture group indices encountered in `bs`,
    in order of appearance (before first-use deduplication). -/
def refs (names : List (Option (List UInt8))) : List UInt8 → List Nat
  | [] => []
  | b :: rest =>
    if b != 36 then refs names rest
    else
      match rest with
      | [] => []
      | c :: more =>
        if c == 36 then refs names more
        else
          match h : findRef (c :: more) with
          | none => refs names (c :: more)
          | some (cap, after) =>
            have _ : after.length < (b :: c :: more).length := by
              have := findRef_lt h; simp at *; omega
            match resolveRef names cap with
            | none => refs names after
            | some g => g :: refs names after
termination_by bs => bs.length

/-- First-use deduplication matching `GroupSlots.scan`. -/
def dedup (acc : List Nat) : List Nat → List Nat
  | [] => acc
  | g :: more => dedup (if g ∈ acc then acc else acc ++ [g]) more

private theorem parseLoop_groups_dedup (names : List (Option (List UInt8)))
    (bs cur : List UInt8) (groups : List Nat) (pieces : List RawPiece) :
    (parseLoop names bs cur groups pieces).groups = dedup groups (refs names bs) := by
  cases bs with
  | nil => rw [parseLoop.eq_def, refs.eq_def]; rfl
  | cons b rest =>
    rw [parseLoop.eq_def, refs.eq_def]
    by_cases hdollar : b != 36
    · simp only [hdollar, ↓reduceIte]
      exact parseLoop_groups_dedup names rest (cur ++ [b]) groups pieces
    · simp only [hdollar, Bool.false_eq_true, ↓reduceIte]
      cases rest with
      | nil => rfl
      | cons c more =>
        by_cases hesc : c == 36
        · simp only [hesc, ↓reduceIte]
          exact parseLoop_groups_dedup names more (cur ++ [36]) groups pieces
        · simp only [hesc, Bool.false_eq_true, ↓reduceIte]
          cases href : findRef (c :: more) with
          | none =>
            simp only
            exact parseLoop_groups_dedup names (c :: more) (cur ++ [36]) groups pieces
          | some p =>
            rcases p with ⟨cap, after⟩
            have _ : after.length < (b :: c :: more).length := by
              have := findRef_lt href; simp at *; omega
            cases hres : resolveRef names cap with
            | none =>
              simp only [hres]
              exact parseLoop_groups_dedup names after cur groups pieces
            | some g =>
              simp only [hres, internGroup, dedup]
              by_cases hmem : g ∈ groups
              · simp only [hmem, ↓reduceIte]
                exact parseLoop_groups_dedup names after [] groups (flush cur pieces ++ [.group (groups.idxOf g)])
              · simp only [hmem, ↓reduceIte]
                exact parseLoop_groups_dedup names after [] (groups ++ [g]) (flush cur pieces ++ [.group groups.length])
termination_by bs.length

theorem refs_lt (names : List (Option (List UInt8))) (bs : List UInt8) :
    ∀ g ∈ refs names bs, g < names.length := by
  cases bs with
  | nil => rw [refs.eq_def]; simp
  | cons b rest =>
    rw [refs.eq_def]
    by_cases hdollar : b != 36
    · simp only [hdollar, ↓reduceIte]
      exact refs_lt names rest
    · simp only [hdollar, Bool.false_eq_true, ↓reduceIte]
      cases rest with
      | nil => simp
      | cons c more =>
        by_cases hesc : c == 36
        · simp only [hesc, ↓reduceIte]
          exact refs_lt names more
        · simp only [hesc, Bool.false_eq_true, ↓reduceIte]
          cases href : findRef (c :: more) with
          | none =>
            simp only
            exact refs_lt names (c :: more)
          | some p =>
            rcases p with ⟨cap, after⟩
            have _ : after.length < (b :: c :: more).length := by
              have := findRef_lt href; simp at *; omega
            cases hres : resolveRef names cap with
            | none =>
              simp only [hres]
              exact refs_lt names after
            | some g =>
              simp only [hres]
              intro x hx
              rcases List.mem_cons.mp hx with rfl | htail
              · exact resolveRef_lt hres
              · exact refs_lt names after x htail
termination_by bs.length

theorem groups_eq_dedup (names : List (Option (List UInt8))) (bs : List UInt8) :
    (parseBytes names bs).groups = dedup [] (refs names bs) :=
  parseLoop_groups_dedup names bs [] [] []

end GateStudy.Contract.Template
