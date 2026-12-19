import TagCalls

open Aeneas Aeneas.Std GateStudy.HandoffProof GateStudy.BranchProof
open GateStudy.FrameProof GateStudy.TagCalls GateStudy.DispatchText
namespace GateStudy.TagDriver

variable {L : Type} {code : Code L} {t : PackedProof.Table}
    (a : NativeProof.Mixed code t) (table : Option PackedProof.Table)

def names (ids : List (Nat × L)) (id : Nat) (l : L) := ids.lookup id = some l

/-- Dispatch labels in emission order. Jumps can refer to a later
    label. As in the Rust match, the first occurrence wins. -/
inductive Sequence (link : Nat → L → Prop) : List (Nat × L) → String → String → Prop where
  | endCall {src out} (stop : Writes src .End out) : Sequence link [] src out
  | next {id : Usize} {l rest src u v w out}
      (label : Writes src (.Label id) u) (body : Block a table link l u v)
      (close : Writes v .Close w) (more : Sequence link rest w out) :
      Sequence link ((id.val,l)::rest) src out

variable {a table} {link : Nat → L → Prop} {src out : String}

theorem sequence {ids : List (Nat × L)} (trace : Sequence a table link ids src out) :
    ∃ blocks text, out = src ++ text ∧ TagText.Labels blocks text ∧
      ∀ p : Program, p.table = table → ∀ id l, names ids id l →
        ∃ body, blocks.lookup id = some body ∧ Node a p link l body := by
  induction trace with
  | endCall stop =>
    refine ⟨_,_,exactText stop,.empty,?_⟩
    simp [names]
  | @next id l rest src u v w out label body close more ih =>
    obtain ⟨blocks,txt,eq,labels,later⟩ := ih
    obtain ⟨b,s,eq',printed,node⟩ := block body
    refine ⟨_,_,?_,.cons id.val printed labels,?_⟩
    · rw [eq,exactText close,eq',exactText label]
      simp [syntaxOf,String.append_assoc]
    intro p same j dest found
    by_cases hit : j = id.val
    · subst j
      simp [names] at found
      subst dest
      exact ⟨b,by simp,node p same⟩
    · obtain ⟨other,matchId,ok⟩ := later p same j dest (by simpa [names,List.lookup,show (j == id.val) = false by simp [hit]] using found)
      exact ⟨other,by simpa [List.lookup,show (j == id.val) = false by simp [hit]] using matchId,ok⟩

inductive Start (a : NativeProof.Mixed code t) (table : Option PackedProof.Table) :
    String → String → Prop where
  | direct {addr : Usize} {src out} (mode : a.table code.entry = true)
      (loaded : table = some t) (address : addr.val = a.pack.address code.entry)
      (call : Writes src (.Direct addr) out) : Start a table src out
  | native {ids src u out} (first : names ids 0 code.entry)
      (beginCall : Writes src .Start u) (calls : Sequence a table (names ids) ids u out) :
      Start a table src out

theorem start (calls : Start a table src out) (size : Nat) :
    ∃ p text link, out = src ++ text ∧ TagText.Entry table size p text ∧
      p.size = size ∧ Labels a p link ∧ Ready a p link code.entry p.entry := by
  cases calls with
  | @direct addr src out mode loaded address call =>
    refine ⟨_,_,fun _ _ => False,exactText call,.table addr.val,rfl,by simp [Labels],?_⟩
    refine ⟨_,rfl,?_⟩
    rw [address]
    exact .table mode loaded
  | @native ids src u out first beginCall trace =>
    obtain ⟨blocks,text,eq,printed,ok⟩ := sequence trace
    refine ⟨_,_,names ids,?_,.native printed,rfl,ok _ rfl,?_⟩
    · rw [eq,exactText beginCall,String.append_assoc]; rfl
    · exact ok _ rfl 0 code.entry first

inductive Prefix : Option PackedProof.Table → Nat → String → Prop where
  | empty (size : Nat) : Prefix none size ""
  | packed (parts : PackedText.Parts) (length : parts.classes.length = 128)
      (valid : ∀ r ∈ parts.exits, Valid r) :
      Prefix (some (PackedText.install parts)) parts.bank (PackedText.source parts)

inductive Render (a : NativeProof.Mixed code t) : Nat → String → Prop where
  | calls {size : Usize} {table src u out} (packed : Prefix table size.val src)
      (bank : Writes src (.Bank size) u) (beginCall : Start a table u out) :
      Render a size.val out

private theorem prefixed {size : Nat} {p : Program} {text : String}
    (h : Prefix table size src) (entry : TagText.Entry table size p text) :
    TagText.Output p (src ++ (TagText.bank ++ toString size ++ TagText.bankEnd) ++ text) := by
  cases h with
  | empty =>
    rw [String.empty_append]
    exact .native entry
  | packed parts len valid =>
    simp only [← String.append_assoc]
    exact .packed parts len valid entry

theorem emitted {size : Nat} (trace : Render a size out) :
    ∃ p link, TagText.Output p out ∧ p.size = size ∧
      Labels a p link ∧ Ready a p link code.entry p.entry := by
  cases trace with
  | @calls size table src u out packed bank beginCall =>
    obtain ⟨p,text,link,eq,entry,same,labels,ready⟩ := start beginCall size.val
    refine ⟨p,link,?_,same,labels,ready⟩
    rw [eq,exactText bank]
    exact prefixed packed entry

end GateStudy.TagDriver
#print axioms GateStudy.TagDriver.sequence
#print axioms GateStudy.TagDriver.start
#print axioms GateStudy.TagDriver.emitted
