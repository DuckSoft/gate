import Frontend.EdgeProof
import TDFA.Language

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.TDFA.Fragment GateStudy.TDFA.Predicate
open GateStudy.TrieProof GateStudy.ClosureProof GateStudy.TableProof GateStudy.EdgeProof
open GateStudy.Spec GateStudy.TDFA.Language

namespace GateStudy.NumberedProof

abbrev PC (r : Regex.Program) := Fin r.size
abbrev Body := Thompson.Expr closure.Edge
abbrev anyByte := closure.Edge.Bytes core.num.U128.MAX

variable {r : Regex.Program} {i j : PC r} {body : Body} {n d : Nat}

inductive Leg (r : Regex.Program) : PC r → closure.Edge → PC r → Prop where
  | fork {q a b i} (op : r.code q = .fork a b) (side : i = a ∨ i = b) : Leg r q .Always i
  | save {q s i} (op : r.code q = .save s i) : Leg r q .Always i
  | start {q i} (op : r.code q = .beginPath i) : Leg r q .Start i
  | stop {q i} (op : r.code q = .endPath i) : Leg r q .End i
  | byte {q i lo hi m} (op : r.code q = .byte lo hi i)
      (ranges : ∀ b, accepts (mask b) (.Bytes m) = true ↔ lo ≤ char b ∧ char b ≤ hi) :
      Leg r q (.Bytes m) i

/-- A structural reading of the numbered instructions. The instruction
    and graph vertex numbers may differ. -/
structure Layout (r : Regex.Program) (body : Body) (d n : Nat) where
  pc : PC r → Nat
  unique : Function.Injective pc
  entry : pc r.entry = 0
  ends : ∀ q, pc q = d ↔ r.code q = .accept
  endNode : ∃ q, pc q = d
  positive : 0 < d
  fresh : d < n
  maskOf : ∀ u lo hi v, r.code u = .byte lo hi v →
    ∃ bits, ∀ b, accepts (mask b) (.Bytes bits) = true ↔ lo ≤ char b ∧ char b ≤ hi
  forward : ∀ u e v, Leg r u e v →
    ∃ other, (pc u,other,pc v) ∈ Wiring.edges .Always body 0 d n ∧
      (∀ a z, enabled a z e = enabled a z other) ∧
      (∀ b, accepts (mask b) e = accepts (mask b) other)
  backward : ∀ t ∈ Wiring.edges .Always body 0 d n,
    ∃ u v, t.1 = pc u ∧ t.2.2 = pc v ∧ Leg r u t.2.1 v

variable {p x y : Path128} {mark : Label Nat Path128} (m : Layout r body d n)

theorem advance (p x : Path128) (b : Fin 128) (ne : x ≠ p) :
    label p anyByte x (x ++ [b]) :=
  .inr ⟨b,ne,rfl,BitProof.all b⟩

theorem skip (h : arc n n (label p anyByte) mark) (split : x ++ y = p)
    (first : mark n []) : mark n x := by
  induction x using List.reverseRecOn generalizing y with
  | nil => exact first
  | append_singleton xs b ih =>
    have ne : xs ≠ p := by
      rintro rfl
      have := congrArg List.length split
      simp at this
    exact h _ _ (ih (y := b::y) (by simpa using split)) (advance p xs b ne)

theorem keep (h : arc n n (label p anyByte) mark) (split : x ++ y = p)
    (first : mark n x) : mark n p := by
  induction y generalizing x with
  | nil => simpa [← split] using first
  | cons b ys ih =>
    have ne : x ≠ p := by
      rintro rfl
      have := congrArg List.length split
      simp at this
    exact ih (x := x ++ [b]) (by simpa using split) (h _ _ first (advance p x b ne))

theorem emit {e} (h : Wiring.holds (label p) (Wiring.edges .Always body 0 d n) mark)
    (leg : Leg r i e j) (seen : mark (m.pc i) x) (test : label p e x y) : mark (m.pc j) y := by
  obtain ⟨other,wire,eps,byte⟩ := m.forward i e j leg
  exact h _ wire x y seen (by simpa only [label,eps,byte] using test)


private theorem through {pos len rest} (hit : Hit r i pos rest len)
    (net : Wiring.holds (label p) (Wiring.edges .Always body 0 d n) mark)
    (finish : arc d d (label p anyByte) mark)
    (split : x ++ y = p) (atPos : x.length = pos) (suffix : bytes y = rest)
    (seen : mark (m.pc i) x) : mark d p := by
  induction hit generalizing x y with
  | accept op =>
    rw [(m.ends _).mpr op] at seen
    exact keep finish split seen
  | fork op side _ ih =>
    exact ih split atPos suffix (emit m net (.fork op side) seen (.inl ⟨rfl,false,by simp,rfl⟩))
  | save op _ ih =>
    exact ih split atPos suffix (emit m net (.save op) seen (.inl ⟨rfl,false,by simp,rfl⟩))
  | start op _ ih =>
    have empty := List.length_eq_zero_iff.mp atPos
    subst x
    exact ih split rfl suffix (emit m net (.start op) seen (.inl ⟨rfl,false,by simp,rfl⟩))
  | stop op _ ih =>
    have nil : y = [] := by simpa [bytes] using suffix
    subst y
    exact ih split atPos suffix
      (emit m net (.stop op) seen (.inl ⟨rfl,true,fun _ => by simpa using split,rfl⟩))
  | byte op test _ ih =>
    cases y with
    | nil => contradiction
    | cons b ys =>
      simp only [bytes,List.map_cons,List.cons.injEq] at suffix
      obtain ⟨rfl,tail⟩ := suffix
      obtain ⟨bits,ranges⟩ := m.maskOf _ _ _ _ op
      have ne : x ≠ p := by
        rintro rfl
        have := congrArg List.length split
        simp at this
      exact ih (x := x ++ [b]) (y := ys) (by simpa using split) (by simp [atPos]) tail
        (emit m net (.byte op ranges) seen (.inr ⟨b,ne,rfl,(ranges b).mpr test⟩))

include m in
theorem sound (ok : (Regex.search r (bytes p)).isSome = true) :
    Predicate.Can (surround (label p anyByte) 0 d
      (Wiring.holds (label p) (Wiring.edges .Always body 0 d n))) 0 d [] p := by
  rintro mark ⟨root,net,finish⟩ first
  obtain ⟨i,le,len,hit⟩ := (Language.search_iff _ _).mp ok
  have room : i ≤ p.length := by simpa [bytes] using le
  have split := List.take_append_drop i p
  have seen := skip root split first
  rw [← m.entry] at seen
  exact through m hit net finish split (by simp [Nat.min_eq_left room])
    (by simp [bytes,List.map_drop]) seen


def Dead (p : Path128) (v : Nat) (x : Path128) :=
  ∀ q, m.pc q = v → ∀ y, x ++ y = p → ∀ len, ¬ Hit r q x.length (bytes y) len

theorem propagate {e} (leg : Leg r i e j) :
    arc (m.pc i) (m.pc j) (label p e) (Dead m p) := by
  rintro x z hx go q eq y split len hit
  obtain rfl := m.unique eq
  cases leg with
  | fork op side =>
    obtain rfl : z = x := by simpa [label,ClosureProof.accepts,enabled] using go
    exact hx _ rfl y split _ (.fork op side hit)
  | save op =>
    obtain rfl : z = x := by simpa [label,ClosureProof.accepts,enabled] using go
    exact hx _ rfl y split _ (.save op hit)
  | start op =>
    obtain ⟨rfl,rfl⟩ : z = x ∧ x = [] := by
      simpa [label,ClosureProof.accepts,enabled] using go
    exact hx _ rfl y split _ (.start op hit)
  | stop op =>
    obtain ⟨rfl,rfl⟩ : z = x ∧ x = p := by
      simpa [label,ClosureProof.accepts,enabled] using go
    have nil : y = [] := by simpa using split
    subst y
    exact hx _ rfl [] split _ (.stop op hit)
  | byte op ranges =>
    rcases go with ⟨_,stop,_,never⟩ | ⟨b,_,rfl,byte⟩
    · contradiction
    simp only [List.length_append,List.length_singleton] at hit
    exact hx _ rfl (b::y) (by simpa using split) _ (.byte op ((ranges b).mp byte) hit)

include m in
theorem complete (can : Predicate.Can (surround (label p anyByte) 0 d
    (Wiring.holds (label p) (Wiring.edges .Always body 0 d n))) 0 d [] p) :
    (Regex.search r (bytes p)).isSome = true := by
  apply (Language.search_iff _ _).mpr
  by_contra no
  have begin (x : Path128) : Dead m p 0 x := by
    intro q eq y split len hit
    obtain rfl := m.unique (eq.trans m.entry.symm)
    subst p
    apply no
    exact ⟨x.length,by simp [bytes],len,by simpa [bytes,List.drop_append] using hit⟩
  have closed : Wiring.holds (label p) (Wiring.edges .Always body 0 d n) (Dead m p) := by
    intro t h
    obtain ⟨u,v,fromEq,toEq,leg⟩ := m.backward t h
    rw [fromEq,toEq]
    exact propagate m leg
  have finish : arc d d (label p anyByte) (Dead m p) := by
    rintro x z hx go q eq y split len _
    have accept := (m.ends _).mp eq
    rcases go with ⟨_,_,_,never⟩ | ⟨b,_,rfl,_⟩
    · contradiction
    exact hx q eq (b::y) (by simpa using split) _ (.accept accept)
  have gone := can (Dead m p) ⟨fun _ z _ _ => begin z,closed,finish⟩ (begin [])
  have existsEnd : ∃ q, m.pc q = d := by
    exact m.endNode
  obtain ⟨q,endEq⟩ := existsEnd
  exact gone q endEq [] (by simp) _ (.accept ((m.ends q).mp endEq))

include m in
theorem recognizes (p : Path128) :
    (Regex.search r (bytes p)).isSome = true ↔
      Search (label p anyByte) (Thompson.meaning (Wiring.interpret (label p) body)) [] p := by
  rw [← Predicate.correct _ _ (Nat.lt_trans m.positive m.fresh) m.fresh (Nat.ne_of_lt m.positive)
    (g := surround (label p anyByte) 0 d
      (Thompson.emit (Wiring.interpret (label p) body) 0 d n))
    ⟨fun _ h => h,fun _ h _ => h⟩]
  rw [← Wiring.emitted _ (always p)]
  exact ⟨sound m,complete m⟩

#print axioms GateStudy.NumberedProof.recognizes
end GateStudy.NumberedProof
