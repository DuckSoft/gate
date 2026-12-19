import PlainEmitProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.ControlProof
open GateStudy.PlainEmitProof
namespace GateStudy.PlainLayoutProof

def encode : Option Nat → Nat
  | none => 0
  | some i => i+1

theorem decode (id : Option Nat) : result (encode id) = id := by
  cases id <;> simp [encode,result]

def tag (count : Nat) := if count ≤ 32768 then 32768 else 2147483648

theorem capacity (count : Nat) (bounded : count ≤ 4 * 1024 * 1024)
    (id : Option Nat) (route : ∀ i, id = some i → i < 4096) :
    count ≤ tag count ∧ tag count + encode id < 2 * tag count := by
  have small : encode id ≤ 4096 := by
    cases id with
    | none => decide
    | some i => exact route i rfl
  unfold tag
  split <;> omega

variable {S : Type} {v : View S (Option U32)} {rows : Slice S} {a : Program}

/-- Compiler-side state metadata. The entry uses the normal location.
    An incoming table cell can encode a terminal row directly, while
    a native edge can also hand off to its ordinary table address. -/
structure Plan where
  table : Usize → Bool
  offset : Usize → Nat
  terminal : Usize → Bool
  winner : Usize → Option Nat

def location (p : Plan) (q : Usize) : Instruction :=
  if p.table q then .table (p.offset q) else .block q.val

def jump (p : Plan) (q : Usize) : Instruction :=
  if p.table q then .table (p.offset q)
  else if p.terminal q then .done (p.winner q) else .block q.val

def cell (p : Plan) (flag : Nat) (q : Usize) :=
  if p.terminal q then flag + encode (p.winner q) else p.offset q

def denotes (p : Plan) (q : Usize) (l : Instruction) : Prop :=
  l = location p q ∨ (p.terminal q = true ∧ l = .done (p.winner q))

structure Compiled (p : Plan) (v : View S (Option U32)) (rows : Slice S) (a : Program) : Prop where
  entry : a.entry = location p 0#usize
  winner : ∀ (q : Usize) r, rows.val[q.val]? = some r → p.winner q = (v.output r).map UScalar.val
  terminal : ∀ (q : Usize) r, rows.val[q.val]? = some r → p.terminal q = true →
    ∀ b, Path.graphic b → (v.edge r (column 0 b)).1 = q
  answer : ∀ (q : Usize) r, rows.val[q.val]? = some r → p.table q = false → a.answer q.val = p.winner q
  native : ∀ (q : Usize) r, rows.val[q.val]? = some r → p.table q = false →
    ∀ b, Path.graphic b →
      let block := a.block q.val
      (NativeProof.choose b.toNat block.fallback block.arms).1 = jump p (v.edge r (column 0 b)).1
  flag : a.tag = tag a.data.length
  limit : a.data.length ≤ 4 * 1024 * 1024
  inside : ∀ q, p.table q = true → p.offset q < a.data.length
  output : ∀ q, p.table q = true → a.data[p.offset q + a.width]? = some (encode (p.winner q))
  stored : ∀ (q : Usize) r, rows.val[q.val]? = some r → p.table q = true →
    ∀ b, Path.graphic b →
      let t := (v.edge r (column 0 b)).1
      p.table t = true ∧ ∃ c, a.classes[b.toNat]? = some c ∧
        a.data[p.offset q + c.toNat]? = some (cell p a.tag t)

def layout {p : Plan} (c : Compiled p v rows a) : Layout v rows a := by
  refine ⟨denotes p, Or.inl c.entry, ?_, ?_⟩
  · intro q l r h read
    rw [← c.winner q r read]
    rcases h with rfl | ⟨_,rfl⟩
    · cases mode : p.table q
      · simp [location,mode,eof,c.answer q r read mode]
      · simp [location,mode,eof,c.output q mode,decode]
    · rfl
  · intro q l r h read b hb
    rcases h with rfl | ⟨last,rfl⟩
    · let t := (v.edge r (column 0 b)).1
      cases mode : p.table q with
      | false =>
        refine ⟨jump p t,?_,?_⟩
        · simp only [location,mode,Bool.false_eq_true,ite_false,next,
            c.native q r read mode b hb]
          rfl
        · change denotes p t (jump p t)
          cases ht : p.table t <;> cases he : p.terminal t <;> simp [denotes,jump,location,ht,he]
      | true =>
        obtain ⟨tab,k,cls,atCell⟩ := c.stored q r read mode b hb
        change p.table t = true at tab
        change a.data[p.offset q + k.toNat]? = some (cell p a.tag t) at atCell
        cases last : p.terminal t with
        | true =>
          refine ⟨.done (p.winner t),?_,Or.inr ⟨last,rfl⟩⟩
          simp [location,mode,next,cls,atCell,cell,last,decode]
        | false =>
          have bound : p.offset t < a.tag := by
            rw [c.flag]
            exact Nat.lt_of_lt_of_le (c.inside t tab)
              (capacity _ c.limit none (by simp)).1
          refine ⟨.table (p.offset t),?_,Or.inl ?_⟩
          · simp [location,mode,next,cls,atCell,cell,last,Nat.not_le_of_lt bound]
          · simp [location,tab,show (v.edge r (column 0 b)).1 = t from rfl]
    · rw [c.terminal q r read last b hb]
      exact ⟨_,rfl,Or.inr ⟨last,rfl⟩⟩

#print axioms capacity
#print axioms layout
end GateStudy.PlainLayoutProof
