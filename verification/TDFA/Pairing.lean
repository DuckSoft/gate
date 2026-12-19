import TDFA.Materialize

/- A finite control invariant discharges pairing for all inputs.
   A group can be absent, open or complete. A later iteration may
   reopen a complete group, overwriting its left endpoint. -/
namespace GateStudy.TDFA.Pairing
open Spec Spec.Path Spec.Regex

inductive Phase where
  | absent | active | complete

def valid (g pos : Nat) (t : Tags) : Phase → Prop
  | .absent => t (2*g) = none ∧ t (2*g+1) = none
  | .active => ∃ l, t (2*g) = some l ∧ l ≤ pos
  | .complete => ∃ l h, t (2*g) = some l ∧ t (2*g+1) = some h ∧ l ≤ h ∧ h ≤ pos

def closed (g : Nat) : Phase → Prop
  | .absent => g ≠ 0
  | .active => False
  | .complete => True

def write (g slot : Nat) (s : Phase) : Option Phase :=
  if slot = 2*g then some .active
  else if slot = 2*g+1 then
    match s with
    | .active => some .complete
    | _ => none
  else some s

variable {g pos : Nat} {t : Tags} {s : Phase}

theorem advance (ok : valid g pos t s) : valid g (pos+1) t s := by
  cases s <;> simp only [valid] at *
  · exact ok
  · obtain ⟨l,lo,bound⟩ := ok
    exact ⟨l,lo,by omega⟩
  · obtain ⟨l,h,lo,hi,le,bound⟩ := ok
    exact ⟨l,h,lo,hi,le,by omega⟩

theorem save {slot : Nat} {u : Phase} (ok : valid g pos t s)
    (step : write g slot s = some u) :
    valid g pos (fun i => if i = slot then some pos else t i) u := by
  unfold write at step
  split at step
  · rename_i eq
    obtain rfl := Option.some.inj step
    exact ⟨pos,by simp [eq],Nat.le_refl _⟩
  · split at step
    · rename_i eq
      cases s <;> simp at step
      subst u
      obtain ⟨l,lo,le⟩ := ok
      exact ⟨l,pos,by simp [eq,lo],by simp [eq],le,Nat.le_refl _⟩
    · rename_i a b
      obtain rfl := Option.some.inj step
      cases s <;> simpa [valid,Ne.symm a,Ne.symm b] using ok

theorem finish (ok : valid g pos t s) (last : closed g s) : (span pos t g).isSome := by
  cases s with
  | absent => simp [span,ok.1,ok.2,show g ≠ 0 from last]
  | active => exact False.elim last
  | complete =>
    obtain ⟨l,h,lo,hi,le,bound⟩ := ok
    simp [span,lo,hi,le,bound]

structure Discipline (r : Program) (g : Nat) where
  allows : Fin r.size → Phase → Prop
  init : allows r.entry .absent
  localStep : ∀ q s, allows q s →
    match r.code q with
    | .fail => True
    | .accept => closed g s
    | .fork a b => allows a s ∧ allows b s
    | .beginPath d | .endPath d | .byte _ _ d => allows d s
    | .save i d => ∃ u, write g i s = some u ∧ allows d u

variable {r : Program} {out : Tags}

theorem visit_ok (d : Discipline r g) (fuel : Nat) (q : Fin r.size)
    (p : Bytes) (left : List (Fin r.size)) (bound : p.length * r.size + left.length ≤ fuel)
    (ctrl : d.allows q s) (ok : valid g pos t s)
    (hit : visit r q pos p left t fuel bound = some out) :
    (span (pos+p.length) out g).isSome := by
  induction fuel generalizing q pos p left t s with
  | zero =>
    by_cases yes : q ∈ left
    · have := List.length_pos_of_mem yes
      omega
    · simp [visit,yes] at hit
  | succ k ih =>
    have next := d.localStep q s ctrl
    rw [visit] at hit
    split at hit
    · cases op : r.code q <;> simp only [op] at hit next
      case fail => contradiction
      case accept =>
        obtain rfl := Option.some.inj hit
        apply finish _ next
        clear hit bound
        induction p with
        | nil => exact ok
        | cons b bs ih => exact advance (by apply ih)
      case fork a b =>
        have alt (x y : Option Tags) (h : (x <|> y) = some out) : x = some out ∨ y = some out := by
          cases x with
          | none => exact Or.inr h
          | some => exact Or.inl h
        rcases alt _ _ hit with h|h
        · exact ih _ _ _ _ next.1 ok h
        · exact ih _ _ _ _ next.2 ok h
      case beginPath =>
        split at hit <;> first | contradiction | exact ih _ _ _ _ next ok hit
      case endPath =>
        split at hit <;> first | contradiction | exact ih _ _ _ _ next ok hit
      case save =>
        obtain ⟨u,step,ctrl'⟩ := next
        exact ih _ _ _ _ ctrl' (save ok step) hit
      case byte =>
        cases p with
        | nil => contradiction
        | cons b bs =>
          simp only at hit
          split at hit
          · rw [List.length_cons,show pos + (bs.length + 1) = pos+1+bs.length by omega]
            exact ih _ _ _ _ next (advance ok) hit
          · contradiction
    · contradiction

theorem search_ok (d : Discipline r g) (p : Bytes) (hit : search r p = some out) :
    (span p.length out g).isSome := by
  obtain ⟨l,start,rest,split,run,_⟩ := List.findSome?_eq_some_iff.mp hit
  have mem : start ∈ List.range (p.length+1) := by rw [split]; simp
  have lt := List.mem_range.mp mem
  have h := visit_ok d _ _ _ _ _ d.init (by exact ⟨rfl,rfl⟩) run
  rwa [List.length_drop,show start + (p.length - start) = p.length by omega] at h

def Numbered (r : Program) (gs : List Nat) := ∀ g ∈ gs, Nonempty (Discipline r g)

theorem project_ok {gs : List Nat} (ok : Numbered r gs) (p : Bytes)
    (hit : search r p = some out) : (project p.length out gs).isSome := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨d⟩ := ok g (by simp)
    obtain ⟨x,head⟩ := Option.isSome_iff_exists.mp (search_ok d p hit)
    obtain ⟨xs,tail⟩ := Option.isSome_iff_exists.mp (ih (fun i h => ok i (by simp [h])))
    simp [project,List.mapM_cons,head,show gs.mapM (span p.length out) = some xs from tail]

def Declared : Routing.Matcher → Prop
  | .pattern prog gs => Numbered prog gs
  | _ => True

theorem paired {n : Nat} {rs : Routing.Rules n} (ok : ∀ i, Declared (rs i).matcher)
    (p : Bytes) : Tracking.Paired rs p := by
  intro i matched
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp matched
  simp only [Routing.captures,hit]
  specialize ok i
  unfold Routing.matchRule at hit
  split at hit
  · contradiction
  · cases e : (rs i).matcher <;> simp only [e,Declared,Routing.Matcher.groups] at ok hit ⊢
    · rfl
    · exact project_ok ok p hit
    · rfl

end GateStudy.TDFA.Pairing
