import TDFA.Wiring

namespace GateStudy.TDFA.Repeat
open Fragment Thompson Wiring

variable {X A : Type}

/-- Count iterations even when the body does not advance the input. -/
def steps (r : Rel X) : Nat → Rel X
  | 0 => Eq
  | k+1 => Fragment.seq r (steps r k)

theorem snoc {r : Rel X} {x y z : X} {k : Nat}
    (h : steps r k x y) (last : r y z) : steps r (k+1) x z := by
  induction k generalizing x with
  | zero => cases (show x = y from h); exact ⟨z,last,rfl⟩
  | succ k ih =>
    obtain ⟨u,hu,hv⟩ := h
    exact ⟨u,hu,ih hv⟩

theorem prepend {r : Rel X} {x y z : X}
    (first : r x y) (h : Star r y z) : Star r x z := by
  induction h with
  | zero => exact .more .zero first
  | more _ last ih => exact .more ih last

theorem iterate (r : Rel X) (x y : X) : Star r x y ↔ ∃ k, steps r k x y := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0,rfl⟩
    | more _ last ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,snoc hk last⟩
  · rintro ⟨k,hk⟩
    induction k generalizing x with
    | zero => cases (show x = y from hk); exact .zero
    | succ k ih =>
      obtain ⟨u,hu,hv⟩ := hk
      exact prepend hu (ih u hv)

/-- Nfa::emit puts one bypass before each optional copy and a final
    epsilon edge after the last copy. Unbounded tails use a private loop. -/
def optional (eps : A) (body : Expr A) : Nat → Expr A
  | 0 => .atom eps
  | k+1 => .orElse (.atom eps) (.concat body (optional eps body k))

def mandatory (body tail : Expr A) : Nat → Expr A
  | 0 => tail
  | k+1 => .concat body (mandatory body tail k)

def rest (eps : A) (body : Expr A) (lo : Nat) : Option Nat → Expr A
  | none => .star body
  | some n => optional eps body (n-lo)

def lower (eps : A) (body : Expr A) (lo : Nat) (hi : Option Nat) :=
  mandatory body (rest eps body lo hi) lo

variable {eps : A} {label : A → Rel X}
local notation "⟦" e "⟧" => meaning (interpret label e)

theorem bounded (id : label eps = Eq) (body : Expr A) (n : Nat) (x y : X) :
    ⟦optional eps body n⟧ x y ↔ ∃ k ≤ n, steps ⟦body⟧ k x y := by
  induction n generalizing x with
  | zero => simp [optional,interpret,meaning,id,steps]
  | succ n ih =>
    simp only [optional,interpret,meaning,alt,Fragment.seq,id,ih]
    constructor
    · rintro (eq|⟨u,hu,k,le,hk⟩)
      · exact ⟨0,Nat.zero_le _,eq⟩
      · exact ⟨k+1,by omega,u,hu,hk⟩
    · rintro ⟨_|k,le,h⟩
      · exact .inl h
      · obtain ⟨u,hu,hk⟩ := h
        exact .inr ⟨u,hu,k,by omega,hk⟩

theorem copies (body tail : Expr A) (n : Nat) (x y : X) :
    ⟦mandatory body tail n⟧ x y ↔ ∃ u, steps ⟦body⟧ n x u ∧ ⟦tail⟧ u y := by
  induction n generalizing x with
  | zero => simp [mandatory,steps]
  | succ n ih =>
    simp only [mandatory,interpret,meaning,Fragment.seq,ih,steps]
    grind

theorem add (r : Rel X) (n m : Nat) (x y : X) :
    steps r (n+m) x y ↔ ∃ u, steps r n x u ∧ steps r m u y := by
  induction n generalizing x with
  | zero => simp [steps]
  | succ n ih =>
    simp only [Nat.succ_add,steps,Fragment.seq,ih]
    grind

theorem correct (id : label eps = Eq) (body : Expr A) (lo : Nat) (hi : Option Nat)
    (valid : ∀ n, hi = some n → lo ≤ n) (x y : X) :
    ⟦lower eps body lo hi⟧ x y ↔
      ∃ k, lo ≤ k ∧ (∀ n, hi = some n → k ≤ n) ∧ steps ⟦body⟧ k x y := by
  have suffix (u : X) :
      ⟦rest eps body lo hi⟧ u y ↔
      ∃ k, (∀ n, hi = some n → lo+k ≤ n) ∧ steps ⟦body⟧ k u y := by
    cases hi with
    | none => simp [rest,interpret,meaning,iterate]
    | some n =>
      have le := valid n rfl
      simp only [rest,bounded id,Option.some.injEq,forall_eq']
      apply exists_congr
      intro k
      exact and_congr_left fun _ => by omega
  unfold lower
  rw [copies]
  simp only [suffix]
  constructor
  · rintro ⟨u,hu,k,hb,hk⟩
    exact ⟨lo+k,by omega,hb,(add _ _ _ _ _).mpr ⟨u,hu,hk⟩⟩
  · rintro ⟨k,le,hb,hk⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨u,hu,hm⟩ := (add _ _ _ _ _).mp hk
    exact ⟨u,hu,m,hb,hm⟩

end GateStudy.TDFA.Repeat
