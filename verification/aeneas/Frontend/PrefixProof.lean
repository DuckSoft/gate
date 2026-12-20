import Frontend.EmissionProof

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.TDFA.Fragment GateStudy.TDFA.Thompson
open GateStudy.TDFA.Wiring GateStudy.TrieProof GateStudy.EdgeProof GateStudy.ClosureProof
open GateStudy.Spec GateStudy.NumberedProof GateStudy.TableProof
namespace GateStudy.PrefixProof

/-- Literal pieces in the anchored expression used for exclusions. The
    HIR may fuse bytes, split them, or append trailing epsilon edges. -/
inductive Word : Body → Path.Bytes → Prop where
  | empty : Word (.atom .Always) []
  | byte {m c} : (∀ b, accepts (mask b) (.Bytes m) = true ↔ char b = c) →
      Word (.atom (.Bytes m)) [c]
  | append {l r u v} : Word l u → Word r v → Word (.concat l r) (u ++ v)

variable {e : Body} {k : Path.Bytes} {p x y : Path128}

theorem Word.sound (word : Word e k)
    (run : meaning (interpret (label p) e) x y) : bytes y = bytes x ++ k := by
  induction word generalizing x y with
  | empty =>
    simp [interpret,meaning,always] at run
    simp [run]
  | byte test =>
    rcases run with ⟨_,_,_,bad⟩|⟨b,_,rfl,matched⟩
    · cases bad
    · simp [bytes,(test b).mp matched]
  | append _ _ il ir =>
    obtain ⟨u,left,right⟩ := run
    rw [ir right,il left,List.append_assoc]

theorem Word.complete (word : Word e k) (split : x ++ y = p)
    (pre : k <+: bytes y) :
    ∃ z, meaning (interpret (label p) e) x z ∧ ∃ rest, z ++ rest = p ∧
      bytes y = k ++ bytes rest := by
  induction word generalizing x y with
  | empty => exact ⟨x,by simp [meaning,interpret,always],y,split,rfl⟩
  | @byte m c test =>
    cases y with
    | nil => simp [bytes] at pre
    | cons b bs =>
      have same : char b = c := by simpa [bytes,eq_comm] using pre
      have ne : x ≠ p := by
        rintro rfl
        have := congrArg List.length split
        simp at this
      exact ⟨x ++ [b],.inr ⟨b,ne,rfl,(test b).mpr same⟩,bs,by simpa using split,
        by simp [bytes,same]⟩
  | @append l r u v _ _ il ir =>
    obtain ⟨tail,eq⟩ := pre
    obtain ⟨mid,left,rest,middle,read⟩ := il split ⟨v ++ tail,by simpa using eq⟩
    have remain : v ++ tail = bytes rest := by
      rw [List.append_assoc,read] at eq
      exact List.append_cancel_left eq
    obtain ⟨z,right,last,done,final⟩ := ir middle ⟨tail,remain⟩
    exact ⟨z,⟨mid,left,right⟩,last,done,by rw [read,final,List.append_assoc]⟩

theorem suffix (x : Path128) : Star (label p anyByte) x p ↔ x <+: p := by
  constructor
  · suffices ∀ y, Star (label p anyByte) x y → x <+: y from this p
    intro y path
    induction path with
    | zero => simp
    | more _ step ih =>
      rcases step with ⟨rfl,_⟩|⟨b,_,rfl,_⟩
      · exact ih
      · exact ih.trans ⟨[b],rfl⟩
  · rintro ⟨ys,h⟩
    induction ys generalizing x with
    | nil => simp at h; subst x; exact .zero
    | cons b ys ih =>
      have ne : x ≠ p := by
        rintro rfl
        have := congrArg List.length h
        simp at this
      exact Repeat.prepend (advance p x b ne) (ih (x ++ [b]) (by simpa using h))

def anchored (body : Body) : Body := .concat (.atom .Start) body

theorem matchesPrefix (word : Word e k) (p : Path128) :
    Predicate.Search (label p anyByte)
      (meaning (interpret (label p) (anchored e))) [] p ↔ k <+: bytes p := by
  constructor
  · rintro ⟨i,j,_,⟨u,start,hit⟩,keep⟩
    have atZero : u = [] := by
      rcases start with ⟨rfl,_,_,h⟩ | ⟨_,_,_,bad⟩
      · simpa [enabled] using h
      · cases bad
    subst u
    obtain ⟨ys,rfl⟩ := (suffix _).mp keep
    have read : bytes j = k := by simpa [bytes] using word.sound hit
    exact ⟨bytes ys,by simp [← read,bytes]⟩
  · intro pre
    obtain ⟨j,hit,ys,eq,_⟩ := word.complete (x := []) (y := p) rfl pre
    exact ⟨[],j,.zero,⟨[],.inl ⟨rfl,false,by simp,rfl⟩,hit⟩,(suffix _).mpr ⟨ys,eq⟩⟩

variable {g : Graph} {v : Usize}

/-- An escaped exclusion compiles to a begin-path assertion followed by
    the literal bytes. Epsilon padding may differ in the HIR layout. -/
structure Exclusion (g : Graph) (k : Path.Bytes) (v : Usize) where
  recognition : Body
  body : Body
  base : Nat
  graph : EdgeProof.Layout g v recognition base
  word : Word body k
  same : AlgebraProof.Equivalent (anchored body) recognition

theorem Exclusion.finish (h : Exclusion g k v) (p : Path128) :
    finalAt g p v ↔ k <+: bytes p := by
  rw [EdgeProof.recognize h.graph,← matchesPrefix h.word p]
  exact congrArg (fun r => Predicate.Search (label p anyByte) r [] p)
    (h.same.preserves p).symm |>.to_iff

theorem exclusion {xs : EmissionProof.Index} {rows : AllocationProof.Adj}
    {body : Body} (done : EmissionProof.Built rows xs) (mem : (v.val,e) ∈ xs)
    (word : Word body k) (same : AlgebraProof.Equivalent (anchored body) e) :
    Nonempty (Exclusion rows.slice k v) := by
  obtain ⟨_,_,view,built⟩ := done
  exact ⟨⟨e,body,_,AllocationProof.layout view built mem,word,same⟩⟩

#print axioms GateStudy.PrefixProof.Exclusion.finish
#print axioms GateStudy.PrefixProof.exclusion
end GateStudy.PrefixProof
