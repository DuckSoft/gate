import Tagged.ArmsProof

open GateStudy.NativeProof GateStudy.Spec GateStudy.HandoffProof
namespace GateStudy.DispatchProof

variable {L S Y : Type}

/-- A block can return a terminal result, delegate the suffix to a
    table or read one byte. The caller defines the transfer state. -/
structure Engine (L S Y : Type) where
  entry : L
  stop : L → Bool
  block : L → Block L
  finish : L → S → Path.Bytes → Option Y
  update : Command → S → S

def destination (a : Block L) (t : L) :=
  t = a.fallback.1 ∨ ∃ arm ∈ a.arms, t = arm.action.1

theorem chosen (a : Block L) (b : Nat) :
    destination a (choose b a.fallback a.arms).1 := by
  obtain ⟨arms,f⟩ := a
  unfold destination
  induction arms with
  | nil => exact .inl rfl
  | cons x xs ih =>
    simp only [choose]
    split
    · exact .inr ⟨x,List.mem_cons_self,rfl⟩
    · rcases ih with h|⟨v,m,h⟩
      · exact .inl h
      · exact .inr ⟨v,List.mem_cons_of_mem _ m,h⟩

/-- Decisions that affect placement, but not the destination or transfer. -/
structure Placement (L : Type) where
  shared : L → Bool
  loops : L → L → Bool
  localOnly : ∀ l t, loops l t = true → l = t

def limit := 12

variable (e : Engine L S Y) (p : Placement L)

/-- Collect pending dispatcher entries through all recursively inlined blocks.
    Remaining depth decreases only on an inline call. -/
def needs (l : L) : Nat → L → Prop
  | 0, t => e.stop l = false ∧ destination (e.block l) t ∧
    p.loops l t = false ∧ e.stop t = false
  | fuel+1, t => e.stop l = false ∧ ∃ j, destination (e.block l) j ∧
    p.loops l j = false ∧ e.stop j = false ∧
      (if p.shared j then j = t else needs j fuel t)

/-- Pending and emitted are finite sets in Rust. This history permits
    any pop order and repeated insertion of an already emitted target. -/
inductive History : (L → Prop) → (L → Prop) → Prop
  | root (start : Bool) (required : e.stop e.entry = false → start = true) :
      History (fun l => l = e.entry ∧ start = true) (fun _ => False)
  | emit {todo done} (prev : History todo done) (l : L) (pending : todo l) (fresh : ¬done l) :
      History (fun q => (todo q ∧ q ≠ l) ∨ needs e p l limit q) (fun q => done q ∨ q = l)
  | skip {todo done} (prev : History todo done) (l : L) (pending : todo l) (old : done l) :
      History (fun q => todo q ∧ q ≠ l) done

theorem cover {todo done : L → Prop} (h : History e p todo done) (t : L)
    (used : (t = e.entry ∧ e.stop t = false) ∨ ∃ l, done l ∧ needs e p l limit t) :
    done t ∨ todo t := by
  induction h with
  | root start required =>
    rcases used with ⟨rfl,h⟩|⟨_,h,_⟩
    · exact .inr ⟨rfl,required h⟩
    · contradiction
  | @emit todo done prev l mem fresh ih =>
    by_cases same : t = l
    · exact .inl (.inr same)
    have older (a : (t = e.entry ∧ e.stop t = false) ∨ ∃ j, done j ∧ needs e p j limit t) :
        (done t ∨ t = l) ∨ (todo t ∧ t ≠ l) ∨ needs e p l limit t :=
      (ih a).elim (fun h => .inl (.inl h)) (fun h => .inr (.inl ⟨h,same⟩))
    rcases used with a|⟨j,prior|rfl,w⟩
    · exact older (.inl a)
    · exact older (.inr ⟨j,prior,w⟩)
    · exact .inr (.inr w)
  | skip prev l mem old ih =>
    by_cases same : t = l
    · exact .inl (same.symm ▸ old)
    exact (ih used).imp_right fun h => ⟨h,same⟩

/-- None denotes re-entry at the outer dispatcher. A local loop reuses
    the enclosing block's remaining depth, even when it changes registers. -/
def resume (p : Placement L) (l t : L) (depth : Nat) : Option Nat :=
  if p.loops l t then some depth
  else if depth = 0 ∨ p.shared t then none else some (depth-1)

def execute (issued : L → Bool) (l : L) (depth : Option Nat) (s : S) :
    Path.Bytes → Option Y
  | [] =>
    if e.stop l || depth.isSome || issued l then e.finish l s [] else none
  | b :: bs =>
    if e.stop l then e.finish l s (b :: bs)
    else if depth.isSome || issued l then
      let action := choose b.toNat (e.block l).fallback (e.block l).arms
      execute issued action.1 (resume p l action.1 (depth.getD limit)) (e.update action.2 s) bs
    else none

variable {issued : L → Bool}

def Ready (issued : L → Bool) (l : L) (depth : Option Nat) : Prop :=
  e.stop l = false → match depth with
    | none => issued l = true
    | some k => ∀ t, needs e p l k t → issued t = true

theorem advance (built : History e p (fun _ => False) (fun l => issued l = true))
    (l t : L) (depth : Option Nat) (ok : Ready e p issued l depth) (live : e.stop l = false)
    (edge : destination (e.block l) t) :
    Ready e p issued t (resume p l t (depth.getD limit)) := by
  have all : ∀ q, needs e p l (depth.getD limit) q → issued q = true := by
    cases depth with
    | some k => exact ok live
    | none =>
      intro q dep
      exact (cover e p built q (.inr ⟨l,ok live,dep⟩)).resolve_right id
  intro dest
  unfold resume
  cases loop : p.loops l t with
  | true =>
    obtain rfl := p.localOnly l t loop
    exact all
  | false =>
    generalize h : depth.getD limit = k at all ⊢
    cases k with
    | zero =>
      simp only [Bool.false_eq_true,↓reduceIte,true_or]
      exact all t ⟨live,edge,loop,dest⟩
    | succ k =>
      cases shared : p.shared t with
      | true =>
        simp only [Bool.false_eq_true,↓reduceIte,or_true]
        exact all t ⟨live,t,edge,loop,dest,by simp [shared]⟩
      | false =>
        simp only [Bool.false_eq_true,Nat.succ_ne_zero,or_self,↓reduceIte,Nat.succ_sub_one]
        intro q dep
        exact all q ⟨live,t,edge,loop,dest,by simpa [shared] using dep⟩

def flat (l : L) (s : S) : Path.Bytes → Option Y
  | [] => e.finish l s []
  | b :: bs =>
    if e.stop l then e.finish l s (b :: bs)
    else
      let action := choose b.toNat (e.block l).fallback (e.block l).arms
      flat action.1 (e.update action.2 s) bs

theorem preserves (built : History e p (fun _ => False) (fun l => issued l = true))
    (l : L) (depth : Option Nat) (s : S) (path : Path.Bytes) (ok : Ready e p issued l depth) :
    execute e p issued l depth s path = flat e l s path := by
  induction path generalizing l depth s with
  | nil =>
    rw [execute,flat]
    cases stop : e.stop l with
    | true => simp
    | false => cases depth <;> simp_all [Ready]
  | cons b bs ih =>
    rw [execute,flat]
    cases stop : e.stop l with
    | true => rfl
    | false =>
      have ready : (depth.isSome || issued l) = true := by
        cases depth with
        | some => rfl
        | none => exact ok stop
      simp only [Bool.false_eq_true,↓reduceIte,ready]
      exact ih _ _ _ (advance e p built l _ depth ok stop (chosen _ _))

structure Schedule (L : Type) where
  placement : Placement L
  issued : L → Bool

def Complete (e : Engine L S Y) (s : Schedule L) :=
  History e s.placement (fun _ => False) (fun l => s.issued l = true)

def run (e : Engine L S Y) (s : Schedule L) := execute e s.placement s.issued e.entry none

theorem entry {s : Schedule L} (built : Complete e s) (state : S) (path : Path.Bytes) :
    run e s state path = flat e e.entry state path := by
  apply preserves e _ built
  intro live
  exact (cover e _ built _ (.inl ⟨rfl,live⟩)).resolve_right id

#print axioms cover
#print axioms advance
#print axioms preserves
#print axioms entry
end GateStudy.DispatchProof
