import Frontend.TableProof
import Spec.Routing

open Aeneas Aeneas.Std GateStudy.TableProof GateStudy.SubsetProof GateStudy.PruningProof
open GateStudy.ClosureProof GateStudy.Spec
namespace GateStudy.TrieProof

abbrev Path128 := List (Fin 128)
def char (b : Fin 128) : UInt8 := UInt8.ofNat b.val
def bytes (p : Path128) := p.map char

variable (g : Graph) (p : Path128) (v : Usize)
def active := full g (p.map mask) v
def finalAt := image (eps g p.isEmpty true) (full g (p.map mask)) v

theorem last :
    active g p v ↔
      (p = [] ∧ v = 0#usize) ∨
      (∃ xs b u, p = xs ++ [b] ∧ active g xs u ∧ ByteEdge g (mask b) u v) ∨
      (∃ u, active g p u ∧ Step g p.isEmpty false u v) := by
  induction p using List.reverseRecOn with
  | nil =>
    constructor
    · intro h
      change Reach g true false [0#usize] v at h
      cases h with
      | seed h => exact .inl ⟨rfl,List.mem_singleton.mp h⟩
      | step prev edge => exact .inr (.inr ⟨_,prev,edge⟩)
    · rintro (⟨_,rfl⟩ | ⟨xs,b,u,h,_⟩ | ⟨u,prev,edge⟩)
      · exact Reach.seed (by simp)
      · simp at h
      · exact Reach.step prev edge
  | append_singleton xs b _ =>
    unfold active
    rw [List.map_append,List.map_singleton,full_append]
    simp only [List.isEmpty_append,
      List.isEmpty_cons,Bool.and_false]
    constructor
    · rintro ⟨u,prev,w,byte,h⟩
      cases h with
      | seed h =>
        obtain rfl := List.mem_singleton.mp h
        exact .inr (.inl ⟨xs,b,u,rfl,prev,byte⟩)
      | step prev' edge => exact .inr (.inr ⟨_,⟨u,prev,w,byte,prev'⟩,edge⟩)
    · rintro (⟨h,_⟩ | ⟨ys,c,u,h,prev,byte⟩ | ⟨_,⟨u,prev,w,byte,h⟩,edge⟩)
      · simp at h
      · simp at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨u,prev,v,byte,.seed (by simp)⟩
      · exact ⟨u,prev,w,byte,.step h edge⟩

theorem endStep :
    finalAt g p v ↔ active g p v ∨ ∃ u, finalAt g p u ∧ Step g p.isEmpty true u v := by
  constructor
  · rintro ⟨u,mem,h⟩
    cases h with
    | seed h => exact .inl (List.mem_singleton.mp h ▸ mem)
    | step prev edge => exact .inr ⟨_,⟨u,mem,prev⟩,edge⟩
  · rintro (mem|⟨_,⟨u,mem,h⟩,edge⟩)
    · exact ⟨v,mem,.seed (by simp)⟩
    · exact ⟨u,mem,.step h edge⟩

/-- Incoming edges of an anchored shared trie. Other rules may add
    arbitrary outgoing branches without changing any existing key. -/
inductive Trie (g : Graph) : Path.Bytes → Usize → Prop
  | root {r} (fresh : r ≠ 0#usize)
      (beginEdge : ∀ a e u, Step g a e u r ↔ a = true ∧ u = 0#usize)
      (noByte : ∀ b u, ¬ ByteEdge g (mask b) u r) : Trie g [] r
  | child {k r c d} (prev : Trie g k r) (fresh : d ≠ 0#usize)
      (noStep : ∀ a e u, ¬ Step g a e u d)
      (incoming : ∀ b u, ByteEdge g (mask b) u d ↔ u = r ∧ char b = c) :
      Trie g (k ++ [c]) d

  | link {k r d} (prev : Trie g k r) (fresh : d ≠ 0#usize)
      (incoming : ∀ a e u, Step g a e u d ↔ u = r)
      (noByte : ∀ b u, ¬ ByteEdge g (mask b) u d) : Trie g k d

variable {g p v} {k : Path.Bytes}

theorem Trie.present (t : Trie g k v) (p : Path128) : active g p v ↔ bytes p = k := by
  induction t generalizing p with
  | @root r fresh edge noByte =>
    rw [last]
    constructor
    · rintro (⟨_,h⟩ | ⟨_,b,u,_,_,hit⟩ | ⟨u,_,step⟩)
      · exact (fresh h).elim
      · exact (noByte b u hit).elim
      · simp [bytes,List.isEmpty_iff.mp ((edge _ _ _).mp step).1]
    · intro h
      simp [bytes] at h
      subst p
      exact .inr (.inr ⟨0#usize,Reach.seed (by simp),(edge _ _ _).mpr ⟨rfl,rfl⟩⟩)
  | @child k r c d prev fresh noStep incoming ih =>
    rw [last]
    constructor
    · rintro (⟨_,h⟩ | ⟨xs,b,u,rfl,prior,hit⟩ | ⟨u,_,step⟩)
      · exact (fresh h).elim
      · obtain ⟨rfl,rfl⟩ := (incoming _ _).mp hit
        exact (List.map_append ..).trans (by rw [← (ih xs).mp prior]; rfl)
      · exact (noStep _ _ _ step).elim
    · induction p using List.reverseRecOn with
      | nil => simp [bytes]
      | append_singleton xs b _ =>
        simp [bytes]
        intro pre eq
        exact .inl ⟨r,(ih xs).mpr pre,(incoming _ _).mpr ⟨rfl,eq⟩⟩

  | link _ fresh incoming noByte ih =>
    rw [last]
    constructor
    · rintro (⟨_,h⟩|⟨_,b,u,_,_,hit⟩|⟨u,mem,step⟩)
      · exact (fresh h).elim
      · exact (noByte b u hit).elim
      · obtain rfl := (incoming _ _ _).mp step
        exact (ih p).mp mem
    · exact fun h => .inr (.inr ⟨_,(ih p).mpr h,(incoming _ _ _).mpr rfl⟩)

theorem Trie.finish (t : Trie g k v) (p : Path128) : finalAt g p v ↔ bytes p = k := by
  induction t with
  | root fresh edge no =>
    rw [endStep,(Trie.root fresh edge no).present]
    refine or_iff_left_of_imp ?_
    rintro ⟨u,_,step⟩
    simp [bytes,List.isEmpty_iff.mp ((edge _ _ _).mp step).1]
  | child t fresh no byte =>
    rw [endStep,(Trie.child t fresh no byte).present]
    exact or_iff_left_of_imp (fun ⟨_,_,step⟩ => (no _ _ _ step).elim)
  | link t fresh incoming noByte ih =>
    rw [endStep,(Trie.link t fresh incoming noByte).present]
    refine or_iff_left_of_imp ?_
    rintro ⟨u,mem,step⟩
    obtain rfl := (incoming _ _ _).mp step
    exact ih.mp mem

/-- Terminal edges of a literal. Exact and segment-prefix locations
    share the same trie. Only a prefix permits a proper extension. -/
structure Literal (g : Graph) (k : Path.Bytes) (extend : Bool) (v : Usize) where
  atKey : Usize
  chain : Trie g k atKey
  fresh : v ≠ 0#usize
  epsilon : ∀ a e u, Step g a e u v ↔ u = atKey ∧ (e = true ∨
      (extend = true ∧ k.getLast? = some 47))
  incoming : ∀ b u, ByteEdge g (mask b) u v ↔ u = v ∨
    (u = atKey ∧ extend = true ∧ k.getLast? ≠ some 47 ∧ char b = 47)

variable {ext : Bool}

def longer (k p : Path.Bytes) : Prop :=
  ∃ rest, p = k ++ rest ∧ (k.getLast? = some 47 ∨ rest.head? = some 47)

private theorem append (h : longer k (bytes p)) (b : Fin 128) : longer k (bytes (p ++ [b])) := by
  obtain ⟨ys,eq,last⟩ := h
  refine ⟨ys ++ [char b],by simp [bytes] at eq ⊢; simp [eq],?_⟩
  cases ys <;> simp_all

theorem Literal.before (t : Literal g k ext v) (p : Path128) :
    active g p v ↔ ext = true ∧ longer k (bytes p) := by
  induction p using List.reverseRecOn with
  | nil =>
    rw [last]
    constructor
    · rintro (⟨_,h⟩ | ⟨_,_,_,h,_⟩ | ⟨u,mem,edge⟩)
      · exact (t.fresh h).elim
      · simp at h
      · obtain ⟨rfl,h⟩ := (t.epsilon _ _ _).mp edge
        simp at h
        exact ⟨h.1,[],by simpa using (t.chain.present []).mp mem,.inl h.2⟩
    · rintro ⟨on,ys,h,cond⟩
      simp [bytes] at h
      obtain ⟨rfl,rfl⟩ := h
      simp at cond
  | append_singleton xs b ih =>
    rw [last]
    constructor
    · rintro (⟨h,_⟩|⟨ys,c,u,e,mem,edge⟩|⟨u,mem,edge⟩)
      · simp at h
      · simp at e
        obtain ⟨rfl,rfl⟩ := e
        rcases (t.incoming _ _).mp edge with rfl|⟨rfl,on,_,slash⟩
        · exact ⟨(ih.mp mem).1,append (ih.mp mem).2 b⟩
        · exact ⟨on,[char b],by rw [← (t.chain.present xs).mp mem]; simp [bytes],.inr (by simpa using slash)⟩
      · obtain ⟨rfl,h⟩ := (t.epsilon _ _ _).mp edge
        simp at h
        exact ⟨h.1,[],by simpa using (t.chain.present _).mp mem,.inl h.2⟩
    · rintro ⟨on,ys,h,cond⟩
      induction ys using List.reverseRecOn with
      | nil =>
        simp at h cond
        exact .inr (.inr ⟨t.atKey,(t.chain.present _).mpr h,
          (t.epsilon _ _ _).mpr ⟨rfl,.inr ⟨on,cond⟩⟩⟩)
      | append_singleton zs c _ =>
        rw [← List.append_assoc] at h
        simp [bytes,-List.append_assoc] at h
        obtain ⟨pre,rfl⟩ := h
        by_cases old : longer k (bytes xs)
        · exact .inr (.inl ⟨xs,b,v,rfl,ih.mpr ⟨on,old⟩,(t.incoming _ _).mpr (.inl rfl)⟩)
        · have no : k.getLast? ≠ some 47 := fun eq => old ⟨zs,pre,.inl eq⟩
          cases zs with
          | nil =>
            simp [no] at cond
            exact .inr (.inl ⟨xs,b,t.atKey,rfl,(t.chain.present _).mpr (by simpa [bytes] using pre),
              (t.incoming _ _).mpr (.inr ⟨rfl,on,no,cond⟩)⟩)
          | cons z zs => exact (old ⟨_,pre,by simpa using cond⟩).elim

theorem Literal.finish (t : Literal g k ext v) (p : Path128) :
    finalAt g p v ↔ bytes p = k ∨ ext = true ∧ longer k (bytes p) := by
  rw [endStep,t.before]
  constructor
  · rintro (mem | ⟨u,mem,edge⟩)
    · exact .inr mem
    · obtain ⟨rfl,_⟩ := (t.epsilon _ _ _).mp edge
      exact .inl ((t.chain.finish p).mp mem)
  · rintro (eq|mem)
    · exact .inr ⟨_,(t.chain.finish p).mpr eq,(t.epsilon _ _ _).mpr ⟨rfl,.inl rfl⟩⟩
    · exact .inl mem

theorem segment (k p : Path.Bytes) :
    Routing.segment k p = true ↔ p = k ∨ longer k p := by
  simp only [Routing.segment,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨rest,rfl⟩,h⟩
    cases rest with
    | nil => simp
    | cons b rest =>
      right
      refine ⟨_,rfl,?_⟩
      simpa [List.getElem?_append_right] using h
  · rintro (rfl|⟨rest,rfl,h⟩)
    · simp
    · exact ⟨⟨rest,rfl⟩,by cases rest <;> simp_all⟩

/-- Escaped exclusion predicates end at a sticky marker. The empty
    exclusion can be compiled directly as a start assertion. -/
inductive Entry (g : Graph) : Path.Bytes → Usize → Prop
  | empty {v : Usize} (incoming : ∀ a e u, Step g a e u v ↔ a = true ∧ u = 0#usize) :
      Entry g [] v
  | after {k : Path.Bytes} {r v : Usize} (t : Trie g k r) (incoming : ∀ a e u, Step g a e u v ↔ u = r) :
      Entry g k v

theorem Entry.live (t : Entry g k v) (p : Path128) :
    (∃ u, active g p u ∧ Step g p.isEmpty false u v) ↔ bytes p = k := by
  cases t with
  | empty incoming =>
    constructor
    · rintro ⟨u,_,h⟩
      simp [bytes,List.isEmpty_iff.mp ((incoming _ _ _).mp h).1]
    · intro eq
      simp [bytes] at eq
      subst p
      exact ⟨0#usize,Reach.seed (by simp),(incoming _ _ _).mpr ⟨rfl,rfl⟩⟩
  | after t incoming => simp [incoming,t.present]

structure Marker (g : Graph) (k : Path.Bytes) (v : Usize) : Prop where
  fresh : v ≠ 0#usize
  entry : Entry g k v
  sticky : ∀ b u, ByteEdge g (mask b) u v ↔ u = v

theorem Marker.before (m : Marker g k v) (p : Path128) :
    active g p v ↔ k <+: bytes p := by
  induction p using List.reverseRecOn with
  | nil =>
    rw [last,m.entry.live]
    have ne : ¬v = 0#usize := m.fresh
    simp only [ne,and_false,false_or,bytes,List.map_nil,List.prefix_nil]
    simp
  | append_singleton xs b ih =>
    rw [last,m.entry.live]
    constructor
    · rintro (⟨h,_⟩|⟨ys,c,u,e,mem,edge⟩|eq)
      · simp at h
      · simp at e
        obtain ⟨rfl,rfl⟩ := e
        obtain rfl := (m.sticky _ _).mp edge
        rw [bytes,List.map_append]
        exact (ih.mp mem).trans (List.prefix_append _ _)
      · rw [eq]
    · rintro ⟨ys,eq⟩
      induction ys using List.reverseRecOn with
      | nil => exact .inr (.inr (by simpa using eq.symm))
      | append_singleton zs c _ =>
        rw [← List.append_assoc] at eq
        simp [bytes,-List.append_assoc] at eq
        exact .inr (.inl ⟨xs,b,v,rfl,ih.mpr ⟨zs,eq.1⟩,(m.sticky _ _).mpr rfl⟩)

theorem Marker.finish (m : Marker g k v) (p : Path128) :
    finalAt g p v ↔ k.isPrefixOf (bytes p) = true := by
  rw [endStep,m.before,List.isPrefixOf_iff_prefix]
  refine or_iff_left_of_imp ?_
  rintro ⟨u,mem,step⟩
  cases m.entry with
  | empty => simp
  | after t incoming =>
    obtain rfl := (incoming _ _ _).mp step
    rw [(t.finish p).mp mem]

#print axioms Trie.present
#print axioms Literal.finish
#print axioms segment
#print axioms Marker.finish
end GateStudy.TrieProof
