import TDFA.Selection
import Shared.TemplateProof
import Aeneas

open Aeneas Aeneas.Std GateStudy.TDFA.Ordered

namespace GateStudy.GroupSlots

/-- Interpolation emits numeric indices after alias resolution. The
    callback ignores out-of-range references and returns the same piece
    index for every occurrence of a group. -/
def scan (count : Nat) (groups : List Nat) : List Nat → List Nat × List Nat
  | [] => (groups,[])
  | g::more =>
    if g < count then
      let pos := groups.idxOf g
      let next := if g ∈ groups then groups else groups ++ [g]
      let tail := scan count next more
      (tail.1,pos::tail.2)
    else scan count groups more

theorem parse (count : Nat) (gs refs : List Nat) (nd : gs.Nodup) :
    let out := scan count gs refs
    gs <+: out.1 ∧ out.1.Nodup ∧
      out.2.map (fun i => out.1[i]?) = (refs.filter (· < count)).map some := by
  induction refs generalizing gs with
  | nil => simp [scan,nd]
  | cons g refs ih =>
    by_cases valid : g < count
    · let next := if g ∈ gs then gs else gs ++ [g]
      have prop : gs <+: next ∧ next.Nodup ∧ next[gs.idxOf g]? = some g := by
        by_cases known : g ∈ gs
        · simp [next,known,nd,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem known),
            List.getElem_idxOf]
        · simp only [next,known,↓reduceIte,List.idxOf_eq_length_iff.mpr known]
          refine ⟨⟨[g],rfl⟩,?_,?_⟩
          · simp [List.nodup_append,nd]; exact fun _ h e => known (e ▸ h)
          · rw [List.getElem?_append_right (by omega)]; simp
      obtain ⟨pre,uniq,eq⟩ := ih next prop.2.1
      have found : (scan count next refs).1[gs.idxOf g]? = some g := by
        obtain ⟨suffix,h⟩ := pre
        rw [← h,List.getElem?_append_left (List.getElem?_eq_some_iff.mp prop.2.2).choose,prop.2.2]
      simp only [scan,valid,↓reduceIte,List.filter_cons,decide_true,List.map_cons]
      exact ⟨prop.1.trans pre,uniq,congrArg₂ List.cons found eq⟩
    · simpa [scan,valid] using ih gs nd

theorem unique {gs : List Nat} (nd : gs.Nodup) : (endpoints gs).Nodup := by
  induction gs with
  | nil => simp [endpoints]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have apart (n : Nat) (lo : 2*x ≤ n) (hi : n ≤ 2*x+1) : n ∉ endpoints xs := by
      intro h
      obtain ⟨y,mem,e⟩ := List.mem_flatMap.mp h
      simp at e
      have : x = y := by omega
      exact fresh (this.symm ▸ mem)
    change (2*x::(2*x+1)::endpoints xs).Nodup
    exact List.nodup_cons.mpr ⟨by simp [apart (2*x) (by omega) (by omega)],
      List.nodup_cons.mpr ⟨apart _ (by omega) (by omega),ih tail⟩⟩

abbrev Index := Nat → Option Usize

/-- Each event records a successful insertion and its key and position. -/
inductive Inserts : List Nat → Index → Prop where
  | empty : Inserts [] (fun _ => none)
  | push {xs : List Nat} {f : Index} {j : Usize} (prev : Inserts xs f)
      (key : Nat) (pos : j.val = xs.length) :
      Inserts (xs ++ [key]) (fun i => if i = key then some j else f i)

theorem Inserts.read {xs : List Nat} {f : Index} (ins : Inserts xs f) (nd : xs.Nodup)
    (i k : Nat) : (f i).map UScalar.val = some k ↔ xs[k]? = some i := by
  induction ins with
  | empty => simp
  | @push xs f j prev key pos ih =>
    have tail := List.nodup_append.mp nd
    by_cases lt : k < xs.length
    · rw [List.getElem?_append_left lt]
      by_cases eq : i = key
      · subst i
        have absent : xs[k]? ≠ some key := fun h =>
          tail.2.2 key (List.mem_of_getElem? h) key (by simp) rfl
        simp [pos,absent,show xs.length ≠ k by omega]
      simp [eq,ih tail.1]
    · rw [List.getElem?_append_right (by omega)]
      have gone := ih tail.1
      rw [List.getElem?_eq_none (by omega)] at gone
      by_cases eq : k = xs.length
      · subst k
        by_cases same : i = key <;> simp [same,pos,gone,eq_comm]
      have pred : k - xs.length = (k - xs.length - 1) + 1 := by omega
      rw [pred]
      by_cases same : i = key <;> simp [same,pos,gone,Ne.symm eq]


/-- One successful iteration of Tracker::new inserts the resolved start
    and end slots, using group numbers after metadata normalization. -/
inductive Pairs : List Nat → Index → Prop where
  | empty : Pairs [] (fun _ => none)
  | pair {gs f} {lo hi : Usize} (prev : Pairs gs f) (g : Nat)
      (left : lo.val = 2*gs.length) (right : hi.val = 2*gs.length+1) :
      Pairs (gs ++ [g]) (fun i =>
        if i = 2*g+1 then some hi else if i = 2*g then some lo else f i)

theorem cells (gs : List Nat) : (endpoints gs).length = 2*gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (2*g::(2*g+1)::endpoints gs).length = _
    simp [ih,Nat.mul_add]

theorem Pairs.inserts {gs f} (pairs : Pairs gs f) : Inserts (endpoints gs) f := by
  induction pairs with
  | empty => exact .empty
  | @pair gs f lo hi prev g left right ih =>
    have l := Inserts.push (j := lo) ih (2*g) (by rw [left,cells])
    have r := Inserts.push (j := hi) l (2*g+1) (by simp [right,cells])
    simpa [endpoints,List.flatMap_append] using r

structure Build {w : Nat} (slots : Fin w → Nat) where
  count : Nat
  refs : List Nat
  index : Index
  pairs : Pairs (scan count [] refs).1 index
  layout : List.ofFn slots = endpoints (scan count [] refs).1

variable {w : Nat} {slots : Fin w → Nat}

theorem Build.read (b : Build slots) (slot k : Nat) :
    (b.index slot).map UScalar.val = some k ↔ (List.ofFn slots)[k]? = some slot := by
  rw [b.layout]
  exact b.pairs.inserts.read (unique (parse b.count [] b.refs (by simp)).2.1) slot k

theorem Build.exactIndex (b : Build slots) (slot : Nat) (k : Fin w) :
    (b.index slot).map UScalar.val = some k.val ↔ slots k = slot := by
  rw [b.read,List.getElem?_eq_getElem (by simp)]
  simp

theorem Build.bound (b : Build slots) (slot : Nat) (j : Usize)
    (hit : b.index slot = some j) : j.val < w := by
  have read := (b.read slot j.val).mp (by rw [hit]; rfl)
  simpa using (List.getElem?_eq_some_iff.mp read).choose

theorem scan_eq_dedup (count : Nat) (acc rs : List Nat) (hlt : ∀ g ∈ rs, g < count) :
    (scan count acc rs).1 = Contract.Template.dedup acc rs := by
  induction rs generalizing acc with
  | nil => rfl
  | cons g more ih =>
    have hg : g < count := hlt g List.mem_cons_self
    have hmore : ∀ x ∈ more, x < count := fun x hx => hlt x (List.mem_cons_of_mem g hx)
    simp only [scan, hg, ↓reduceIte, Contract.Template.dedup]
    exact ih _ hmore

/-- Connects the Aeneas-extracted `interpolate::parse` group vector directly
    to `GroupSlots.scan`, discharging the interpolation boundary. -/
theorem from_parse (name_bytes : Slice Std.U8)
    (name_spans : Slice (Option (Std.Usize × Std.Usize)))
    (bytes : Slice Std.U8)
    (hvalid : TemplateProof.SpansValid name_bytes name_spans)
    (out : interpolate.RawTemplate)
    (hcall : interpolate.parse name_bytes name_spans bytes = .ok out) :
    out.groups.val.map UScalar.val =
      (scan name_spans.val.length []
        (Contract.Template.refs (TemplateProof.decodeNames name_bytes name_spans)
          (TemplateProof.sliceBytes bytes))).1 := by
  rw [TemplateProof.parse_groups_dedup name_bytes name_spans bytes hvalid out hcall]
  symm
  refine scan_eq_dedup _ _ _ fun g hg => ?_
  simpa [TemplateProof.decodeNames] using Contract.Template.refs_lt _ _ g hg

#print axioms GateStudy.GroupSlots.parse
#print axioms GateStudy.GroupSlots.scan_eq_dedup
#print axioms GateStudy.GroupSlots.from_parse
#print axioms GateStudy.GroupSlots.Build.exactIndex
#print axioms GateStudy.GroupSlots.Build.bound
end GateStudy.GroupSlots
