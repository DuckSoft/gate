import Frontend.DfaProof
import TDFA.Dispatch

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.ControlProof GateStudy.TDFA
namespace GateStudy.PlainProof

variable {n : Nat} {rules : Routing.Rules n} {S : Type}
  {v : View S (Option U32)} {rows : Slice S}

/-- Only the backward closure property of the live sets is needed.
    An overapproximation can select a larger backend but cannot lose tags. -/
structure NoTags (rules : Routing.Rules n) (v : View S (Option U32)) (rows : Slice S) where
  live : Usize → Fin n → Prop
  root : ∀ i, ¬ live 0#usize i
  seed : ∀ (q : Usize) a, rows.val[q.val]? = some a → ∀ (i : Fin n),
    (v.output a).map UScalar.val = some i.val → (rules i).matcher.groups ≠ [] → live q i
  back : ∀ (q : Usize) a, rows.val[q.val]? = some a → ∀ b, Path.graphic b → ∀ (i : Fin n),
    live (v.edge a (column 0 b)).1 i → live q i

theorem needed (info : NoTags rules v rows) (p : Path.Bytes) (valid : p.all Path.graphic)
    (q : Usize) {ops out} (run : trace v rows q (p.map (column 0)) = some (ops,out))
    (i : Fin n) (win : out.map UScalar.val = some i.val)
    (tags : (rules i).matcher.groups ≠ []) : info.live q i := by
  induction p generalizing q ops with
  | nil =>
    simp only [List.map_nil,trace,Option.map_eq_some_iff] at run
    obtain ⟨a,read,e⟩ := run
    exact info.seed q a read i (by rw [(Prod.mk.inj e).2,win]) tags
  | cons b bs ih =>
    obtain ⟨hb,tail⟩ := Bool.and_eq_true_iff.mp valid
    simp only [List.map_cons,trace,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨a,read,⟨rest,result⟩,step,_,eq⟩ := run
    exact info.back q a read b hb i (ih tail _ step)

def select (n : Nat) (v : View S (Option U32)) (rows : Slice S) (p : Path.Bytes) :=
  (trace v rows 0#usize (p.map (column 0))).bind fun x =>
    decode n p.length (x.2.map UScalar.val,[])

theorem selection (info : NoTags rules v rows) (answers : DfaProof.Answers rules 0 v rows)
    {p : Path.Bytes} (valid : Path.Canonical p) :
    select n v rows p = some (Routing.select rules p) := by
  obtain ⟨ops,out,run,win⟩ := answers p valid
  simp only [select,run,Option.bind_some,win]
  cases h : Routing.winner rules p with
  | none => simp [Routing.select,h,decode]
  | some i =>
    rw [h,Option.map_some] at win
    have empty : (rules i).matcher.groups = [] := by
      by_contra ne
      exact info.root i (needed info p (Path.canonical_of_success valid).2.2 _ run i win ne)
    have ok := ((Routing.winner_iff rules p i).mp h).1
    obtain ⟨tags,matched⟩ := Option.isSome_iff_exists.mp ok
    rw [(Routing.hit_iff rules p i []).mpr ⟨(Routing.winner_iff rules p i).mp h,
      by simp [Routing.captures,matched,empty,Regex.project]⟩]
    simp [decode,i.isLt,spans]

/-- The two simulation calls in automaton minimization and Plan::new
    point in opposite directions. Check liveness on the original minimized
    DFA, before the trie duplicates states by input history. -/
theorem partitioned {T U : Type} {original : View T (Option U32)}
    {raw : Slice T} {plan : View U (Option U32)} {locations : Slice U}
    {input : RouteProof.Boundary rules} {merge project : Slice Usize}
    (layout : DfaProof.Layout input original raw)
    (minimize : simulation.check (reader 128#usize original v) raw rows merge = .ok true)
    (info : NoTags rules v rows)
    (partition : simulation.check (reader 128#usize plan v) locations rows project = .ok true)
    {p : Path.Bytes} (valid : Path.Canonical p) :
    select n plan locations p = some (Routing.select rules p) := by
  have h := selection info (DfaProof.minimized layout minimize) valid
  obtain ⟨_,_,left,right⟩ := canonical 128#usize plan v partition 0 (by decide) valid
  unfold select at h ⊢
  rw [left,← right]
  exact h

#print axioms needed
#print axioms selection
#print axioms partitioned
end GateStudy.PlainProof
