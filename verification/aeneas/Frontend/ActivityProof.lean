import Frontend.PruningProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.PruningProof
namespace GateStudy.ActivityProof

abbrev Owner := Option (Usize × pruning.Part)
abbrev Owners := Slice Owner
abbrev States := Slice pruning.Activity

def belongs (o : Owners) (q : Usize) : Owner := o.val[q.val]?.join

def view (o : Owners) : View Usize where
  owner q := (belongs o q).map Prod.fst
  accept q := (belongs o q).map Prod.snd = some .Accept
  marker q := (belongs o q).map Prod.snd = some .Marker
  pending q := (belongs o q).map Prod.snd = some .Exclusion

def flag (x : Owner) (j : Usize) (p : pruning.Part) := x = some (j,p)

structure Added (s t : States) (x : Owner) : Prop where
  length : t.val.length = s.val.length
  fields : ∀ j : Usize, ∀ a b, s.val[j.val]? = some a → t.val[j.val]? = some b →
    (b.accepted ↔ a.accepted ∨ flag x j .Accept) ∧
    (b.excluded ↔ a.excluded ∨ flag x j .Marker) ∧
    (b.pending ↔ a.pending ∨ flag x j .Exclusion)

def mark (a : pruning.Activity) : pruning.Part → pruning.Activity
  | .Main => a
  | .Accept => {a with accepted := true}
  | .Marker => {a with excluded := true}
  | .Exclusion => {a with pending := true}

private theorem update {s : States} {i : Usize} {a : pruning.Activity}
    (h : s.val[i.val]? = some a) (p : pruning.Part) :
    Added s (s.set i (mark a p)) (some (i,p)) := by
  refine ⟨by simp,?_⟩
  intro j old new oh nh
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  by_cases eq : i = j
  · subst j
    obtain rfl := Option.some.inj (h.symm.trans oh)
    simp [lt] at nh
    subst new
    cases p <;> simp [flag,mark]
  · have ne : i.val ≠ j.val := fun e => eq (UScalar.eq_of_val_eq e)
    simp [ne,oh] at nh
    subst new
    simp [flag,eq]

variable {o : Owners} {s t : States} {q : Usize} {xs : Nodes Usize}

def insertNode (q : Usize) (xs : Nodes Usize) : Nodes Usize :=
  fun x => xs x ∨ x = q

private theorem has_more (j : Usize) (p : pruning.Part) (f : Usize → Prop)
    (hf : f q ↔ (belongs o q).map Prod.snd = some p) :
    has (view o) (insertNode q xs) j f ↔ has (view o) xs j f ∨ flag (belongs o q) j p := by
  have pair : ((view o).owner q = some j ∧ f q) ↔ flag (belongs o q) j p := by
    rw [hf]
    simp only [view,flag]
    cases belongs o q with
    | none => simp
    | some entry => cases entry; simp
  rw [← pair]
  simp only [has,insertNode,or_and_right,exists_or]
  simp

theorem extend (initial : Summary (view o) xs s) (step : Added s t (belongs o q)) :
    Summary (view o) (insertNode q xs) t := by
  constructor
  · intro x i own
    obtain ⟨r,hr⟩ := initial.covers x i own
    have lt := (List.getElem?_eq_some_iff.mp hr).choose
    exact ⟨_, List.getElem?_eq_getElem (step.length.symm ▸ lt : i.val < t.val.length)⟩
  · intro i b hb
    have lt := (List.getElem?_eq_some_iff.mp hb).choose
    rw [step.length] at lt
    have ha := List.getElem?_eq_getElem lt
    obtain ⟨a1,a2,a3⟩ := initial.fields i _ ha
    obtain ⟨b1,b2,b3⟩ := step.fields i _ b ha hb
    unfold blocked at a2 ⊢
    rw [b1,b2,b3,a1,a2,a3,
        has_more i .Accept (view o).accept Iff.rfl,
        has_more i .Marker (view o).marker Iff.rfl,
        has_more i .Exclusion (view o).pending Iff.rfl]
    simp

private theorem loop (active : Slice Usize) (i : Usize) (rest : List Usize)
    (tail : active.val.drop i.val = rest) (initial : Summary (view o) xs s)
    (run : pruning.summarize_loop o active s i = .ok t) :
    Summary (view o) (fun q => xs q ∨ q ∈ rest) t := by
  induction rest generalizing i s xs with
  | nil =>
    have stop : ¬ i < active.len := by simpa using tail
    rw [pruning.summarize_loop.eq_def] at run
    simp [stop] at run
    subst t
    simpa using initial
  | cons x ys ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [pruning.summarize_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok,inc] at run
    obtain ⟨owner,read,h⟩ := bind_inv run
    obtain ⟨m,app,go⟩ := bind_inv h
    have added : Added s m (belongs o x) := by
      simp only [belongs,read_inv read,Option.join_some]
      cases owner with
      | none =>
        simp at app
        subst m
        refine ⟨rfl,?_⟩
        intro i a b ha hb
        obtain rfl := Option.some.inj (ha.symm.trans hb)
        simp [flag]
      | some entry =>
        obtain ⟨rank,part⟩ := entry
        cases part with
        | Main =>
          simp at app
          subst m
          refine ⟨rfl,?_⟩
          intro i a b ha hb
          obtain rfl := Option.some.inj (ha.symm.trans hb)
          simp [flag]
        | Accept | Exclusion | Marker =>
          simp only [Slice.index_mut_usize] at app
          obtain ⟨⟨a,back⟩,access,done⟩ := bind_inv app
          obtain ⟨v,readV,eq⟩ := bind_inv access
          simp at eq done
          obtain ⟨rfl,rfl⟩ := eq
          subst m
          first
          | exact update (read_inv readV) .Accept
          | exact update (read_inv readV) .Exclusion
          | exact update (read_inv readV) .Marker
    simpa [insertNode,or_assoc] using ih k rest (extend initial added) go

structure Blank (o : Owners) (s : States) : Prop where
  covers : ∀ q i, (view o).owner q = some i → i.val < s.val.length
  zero : ∀ r ∈ s.val, r.accepted = false ∧ r.excluded = false ∧ r.pending = false

theorem summary_correct (active : Slice Usize) (blank : Blank o s)
    (run : pruning.summarize o active s = .ok t) :
    Summary (view o) (fun q => q ∈ active.val) t := by
  have initial : Summary (view o) (fun _ => False) s := by
    constructor
    · exact fun q i h => ⟨_,List.getElem?_eq_getElem (blank.covers q i h)⟩
    · intro i r h
      obtain ⟨a,b,c⟩ := blank.zero r (List.mem_of_getElem? h)
      simp [a,b,c,blocked,has]
  simpa using loop active 0#usize active.val (by simp) initial run

#print axioms summary_correct

def retained (o : Owners) (xs : Nodes Usize) (s : States) (cut : Option Usize) :
    Nodes Usize := fun q => xs q ∧ pruning.retain (belongs o q) s cut = .ok true

theorem retain_correct (cut : Option Usize) (flags : Summary (view o) xs s) :
    retained o xs s cut = prune (view o) xs s cut := by
  funext x
  cases own : belongs o x with
  | none => simp [retained,prune,view,own,pruning.retain]
  | some entry =>
    obtain ⟨rank,p⟩ := entry
    obtain ⟨row,cell⟩ := flags.covers x rank (by simp [view,own])
    have read := read_at cell
    cases p <;> cases bit : row.excluded <;>
      simp [retained,prune,view,own,pruning.retain,cell,read,bit]

#print axioms retain_correct
end GateStudy.ActivityProof
