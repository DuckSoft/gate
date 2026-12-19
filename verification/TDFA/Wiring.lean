import TDFA.Predicate

namespace GateStudy.TDFA.Wiring
open Fragment Thompson Predicate

variable {A X : Type}

def interpret (label : A → Rel X) : Expr A → Expr (Rel X)
  | .atom x => .atom (label x)
  | .orElse l r => .orElse (interpret label l) (interpret label r)
  | .concat l r => .concat (interpret label l) (interpret label r)
  | .star body => .star (interpret label body)

theorem size (label : A → Rel X) (e : Expr A) : count (interpret label e) = count e := by
  induction e <;> simp_all [interpret,count]

abbrev Edges (A : Type) := List (Nat × A × Nat)

def edges (eps : A) : Expr A → Nat → Nat → Nat → Edges A
  | .atom x, a, b, _ => [(a,x,b)]
  | .orElse l r, a, b, n => edges eps l a b n ++ edges eps r a b (n+count l)
  | .concat l r, a, b, n => edges eps l a n (n+1) ++ edges eps r n b (n+1+count l)
  | .star body, a, b, n =>
    (a,eps,n)::(edges eps body n (n+1) (n+2) ++ [(n+1,eps,n),(n,eps,b)])

def holds (label : A → Rel X) (es : Edges A) : Net Nat X :=
  fun p => ∀ e ∈ es, arc e.1 e.2.2 (label e.2.1) p

theorem emitted {eps : A} (label : A → Rel X) (id : label eps = Eq)
    (e : Expr A) (a b n : Nat) :
    holds label (edges eps e a b n) = emit (interpret label e) a b n := by
  induction e generalizing a b n with
  | atom => funext p; simp [holds,edges,interpret,emit]
  | orElse l r il ir | concat l r il ir =>
    funext p
    simp only [edges,interpret,emit,size,← il,← ir,holds,both,List.mem_append]
    grind
  | star body ih =>
    funext p
    simp only [edges,interpret,emit,← ih,holds,both,List.mem_cons,List.mem_append,List.not_mem_nil]
    simp [or_imp,forall_and,id,and_assoc]

def predicate (eps any : A) (e : Expr A) (b n : Nat) : Edges A :=
  (0,any,0)::(edges eps e 0 b n ++ [(b,any,b)])

theorem summary {eps any : A} (label : A → Rel X) (id : label eps = Eq)
    (e : Expr A) (b n : Nat) :
    holds label (predicate eps any e b n) =
      surround (label any) 0 b (emit (interpret label e) 0 b n) := by
  rw [← emitted label id]
  funext p
  simp [predicate,holds,surround,both,List.mem_append,or_imp,forall_and]

theorem recognizes {eps any : A} {g : Net Nat X} {e : Expr A} {b n : Nat}
    {label : A → Rel X} (id : label eps = Eq) (endId : 0 < b) (fresh : b < n)
    (layout : Isolated g 0 b (block n (count e)) (holds label (predicate eps any e b n)))
    (x y : X) : Can g 0 b x y ↔ Search (label any) (meaning (interpret label e)) x y := by
  rw [summary label id,← size label e] at layout
  exact Predicate.correct _ _ (Nat.lt_trans endId fresh) fresh (Nat.ne_of_lt endId) layout x y

end GateStudy.TDFA.Wiring
