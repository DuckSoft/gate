import TDFA.Wiring

namespace GateStudy.TDFA.Batch
open Thompson Wiring

variable {A : Type} {eps any : A}

/-- Compiling a body may only enter the exit vertex or a private node.
    In particular no child may re-enter the shared search root. -/
theorem destinations (eps : A) (body : Expr A) (a b n : Nat)
    {e : Nat × A × Nat} (h : e ∈ edges eps body a b n) :
    e.2.2 = b ∨ block n (count body) e.2.2 := by
  induction body generalizing a b n with
  | atom => simp [edges] at h; subst e; simp
  | orElse l r il ir | concat l r il ir =>
    simp only [edges,List.mem_append] at h
    simp only [block,count] at *
    rcases h with h | h
    · have := il _ _ _ h; omega
    · have := ir _ _ _ h; omega
  | star body ih =>
    simp only [edges,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
    simp only [block,count] at *
    rcases h with rfl | h | rfl | rfl
    · simp; omega
    · have := ih _ _ _ h; omega
    · simp; omega
    · simp

def chunk (eps any : A) (body : Expr A) (n : Nat) : Edges A :=
  edges eps body 0 n (n+1) ++ [(n,any,n)]

def Private (n k : Nat) (es : Edges A) : Prop :=
  ∀ e ∈ es, n ≤ e.2.2 ∧ e.2.2 < k

theorem owned (eps any : A) (body : Expr A) (n : Nat) :
    Private n (n+1+count body) (chunk eps any body n) := by
  intro e h
  simp only [chunk,List.mem_append,List.mem_singleton] at h
  rcases h with h|rfl
  · have := destinations _ _ _ _ _ h
    unfold block at this
    omega
  · simp; omega

/-- Interleave regex predicates and other append-only fragments (including
    anchored trie extensions). Node zero already exists before the batch. -/
inductive Built (eps any : A) : Nat → Edges A → List (Nat × Expr A) → Prop where
  | root : Built eps any 1 [(0,any,0)] []
  | extend {n k es more xs} : Built eps any n es xs → n ≤ k →
      Private n k more → Built eps any k (es ++ more) xs
  | add {n es xs} (body) : Built eps any n es xs →
      Built eps any (n+1+count body) (es ++ chunk eps any body n) ((n,body)::xs)

variable {n : Nat} {es : Edges A} {xs : List (Nat × Expr A)}

structure Isolated (eps any : A) (n : Nat) (es : Edges A) (v : Nat) (body : Expr A) : Prop where
  positive : 0 < v
  fits : v+1+count body ≤ n
  included : ∀ e ∈ predicate eps any body v (v+1), e ∈ es
  excluded : ∀ e ∈ es, e ∈ predicate eps any body v (v+1) ∨
    Predicate.Outside 0 v (block (v+1) (count body)) e.2.2

theorem Isolated.more {k v body} {extra : Edges A}
    (old : Isolated eps any n es v body) (le : n ≤ k) (own : Private n k extra) :
    Isolated eps any k (es ++ extra) v body := by
  have := old.fits
  refine ⟨old.positive,by omega,fun e h => List.mem_append_left _ (old.included e h),?_⟩
  intro e h
  rcases List.mem_append.mp h with h|h
  · exact old.excluded e h
  · have := own e h
    right
    unfold Predicate.Outside block
    omega

structure Invariant (eps any : A) (n : Nat) (es : Edges A) (xs : List (Nat × Expr A)) : Prop where
  positive : 0 < n
  root : (0,any,0) ∈ es
  previous : ∀ e ∈ es, e = (0,any,0) ∨ (0 < e.2.2 ∧ e.2.2 < n)
  valid : ∀ v body, (v,body) ∈ xs → Isolated eps any n es v body

theorem Invariant.more {k} {extra : Edges A} (old : Invariant eps any n es xs)
    (le : n ≤ k) (own : Private n k extra) : Invariant eps any k (es ++ extra) xs := by
  have := old.positive
  refine ⟨by omega,List.mem_append_left _ old.root,?_,
    fun v body h => (old.valid v body h).more le own⟩
  intro e h
  rcases List.mem_append.mp h with h|h
  · exact (old.previous e h).imp_right fun _ => by omega
  · have := own e h
    exact .inr (by omega)

theorem separate (built : Built eps any n es xs) : Invariant eps any n es xs := by
  induction built with
  | root => exact ⟨by decide,by simp,by simp,by simp⟩
  | extend _ le own ih => exact ih.more le own
  | @add n es xs body _ ih =>
    have larger := ih.more (by omega) (owned eps any body n)
    refine { larger with valid := ?_ }
    intro v x h
    rcases List.mem_cons.mp h with eq|h
    · cases eq
      refine ⟨ih.positive,Nat.le_refl _,?_,?_⟩
      · intro e mem
        rcases List.mem_cons.mp mem with rfl|h
        · exact larger.root
        · exact List.mem_append_right _ h
      · intro e mem
        rcases List.mem_append.mp mem with h|h
        · rcases ih.previous e h with rfl|lt
          · exact .inl List.mem_cons_self
          · right; unfold Predicate.Outside block; omega
        · exact .inl (List.mem_cons_of_mem _ h)
    · exact larger.valid v x h

end GateStudy.TDFA.Batch
