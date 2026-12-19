import TDFA.Certificate
import Proof.Native

/- Relate the generated offset convention to the existing routing and
   authorization contracts. Only the original TDFA needs a separate
   correspondence proof against the ordered regex specification. -/
namespace GateStudy.TDFA
open GateStudy.Spec GateStudy.Spec.Path GateStudy.Spec.Routing

def encode : Spans → List Nat
  | [] => []
  | none :: rest => 0 :: 0 :: encode rest
  | some s :: rest => (s.lo + 1) :: (s.hi + 1) :: encode rest

def spans (len : Nat) : List Nat → Option Spans
  | [] => some []
  | 0 :: 0 :: rest => (spans len rest).map (none :: ·)
  | (l+1) :: (h+1) :: rest =>
    if l ≤ h ∧ h ≤ len then (spans len rest).map (some ⟨l,h⟩ :: ·) else none
  | _ => none

theorem spans_roundtrip (len : Nat) (xs : Spans)
    (valid : ∀ s ∈ xs, ∀ p, s = some p → p.lo ≤ p.hi ∧ p.hi ≤ len) :
    spans len (encode xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun s mem => valid s (List.mem_cons_of_mem _ mem))
    cases x with
    | none => simp [encode, spans, tail]
    | some p => simp [encode, spans, tail, valid _ (by simp) p rfl]

-- The outer option rejects an unbound ID. A malformed winning span is
-- terminal. Neither condition can cause selection of another route.
def decode (n len : Nat) (out : Output) : Option (Selection n) :=
  match out.1 with
  | none => if out.2.isEmpty then some .miss else none
  | some i => if h : i < n then
      some (match spans len out.2 with
        | some xs => .hit ⟨i,h⟩ xs
        | none => .invalid ⟨i,h⟩)
    else none

variable {n m : Nat} {α : Type}

/-- The open obligation about source compilation, independently of all
    later optimizations, handoffs and packed representations. -/
def Represents (g : Machine) (rules : Rules n) (p : Bytes) : Prop :=
  match select rules p with
  | .miss => run g p = (none, [])
  | .hit i xs => run g p = (some i.val, encode xs)
  | .invalid _ => False

theorem represented {g : Machine} {rules : Rules n} {p : Bytes} (ok : Represents g rules p) :
    decode n p.length (run g p) = some (select rules p) := by
  unfold Represents at ok
  cases h : select rules p <;> rw [h] at ok
  case miss => rw [ok]; rfl
  case invalid => contradiction
  case hit i xs =>
    obtain ⟨size, valid⟩ := hit_valid h
    have valid' : ∀ s ∈ xs, ∀ x, s = some x → x.lo ≤ x.hi ∧ x.hi ≤ p.length := by
      intro s mem x eq
      obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp mem
      have bj : j < (rules i).matcher.groups.length := by omega
      have pair := valid ((rules i).matcher.groups[j], xs[j]) (by
        apply List.mem_iff_getElem.mpr
        exact ⟨j, by simp [size, bound], by simp⟩)
      rw [eq] at pair
      exact pair
    simp [ok, decode, i.isLt, spans_roundtrip _ xs valid']

theorem checked_dispatch (site : Site n m α) (ctx : Context n m)
    {g h : Machine} {groups : Array Nat} {c : Certificate}
    (ok : accepts groups g h c)
    (source : ∀ p, Canonical p → Represents g site.rules p)
    (t : Native.Table) (provider : Fin m → Nat)
    (linked : ∀ k b, site.policies k = .oidc b → Native.lookup t k.val = some ⟨provider k, b⟩)
    (raw p : Bytes) (path : canon raw = some p) :
    (decode n p.length (run h p)).map
      (dispatch site ctx (Native.decision (Native.arms t 0) provider)) =
    some (decidePath site ctx raw) := by
  rw [← normalized ok path, represented (source p (canonical_of_success path).1)]
  exact congrArg some (Native.dispatch_agrees site ctx t provider linked raw p path)

end GateStudy.TDFA
