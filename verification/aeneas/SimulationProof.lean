import Simulation
import Loops

open Aeneas Aeneas.Std GateStudy.Loops

namespace GateStudy.ControlProof

/-- An output label for each end-of-input state and a destination
    and program ID at each column. The plain DFA has constant program ID 0. -/
structure View (T Y : Type) where
  width : Usize
  output : T → Y
  edge : T → Usize → Usize × Usize

variable {T Y : Type} [DecidableEq Y] (v : View T Y)

def reader : simulation.MachineRow T where
  WIDTH := .ok v.width
  same_finish a b := .ok (decide (v.output a = v.output b))
  edge a k := .ok (v.edge a k)

def SameEdge (m : Slice Usize) (a b : T) (k : Usize) : Prop :=
  (v.edge a k).2 = (v.edge b k).2 ∧ m.val[(v.edge a k).1.val]? = some (v.edge b k).1

variable {m : Slice Usize} {src dst : Slice T}

private theorem edges_ok (a b : T) (j : Usize) (lt : j < v.width)
    (i : Usize) (lo : i.val ≤ j.val)
    (pass : simulation.edges_loop (reader v) a b m i = .ok true) : SameEdge v m a b j := by
  have inside : i < v.width := by scalar_tac
  rw [simulation.edges_loop.eq_def] at pass
  obtain ⟨p,la,ea⟩ : ∃ p la, v.edge a i = (p,la) := ⟨_,_,rfl⟩
  obtain ⟨q,lb,eb⟩ : ∃ q lb, v.edge b i = (q,lb) := ⟨_,_,rfl⟩
  simp only [reader, bind_ok, ite_eq_left inside, ea, eb] at pass
  change (if (la != lb) then Result.ok false else do
      let dest ← m.index_usize p
      if dest != q then Result.ok false else do
        let n ← (i + 1#usize : Result Usize)
        simulation.edges_loop (reader v) a b m n) = .ok true at pass
  split at pass
  · simp at pass
  rename_i op
  obtain ⟨x,at_i,h⟩ := bind_inv pass
  split at h
  · simp at h
  rename_i eq
  obtain ⟨k,next,go⟩ := bind_inv h
  by_cases same : i = j
  · subst i
    have cell := read_inv at_i
    simp at op eq
    simp only [SameEdge, ea, eb, cell, Option.some.injEq]
    exact ⟨by scalar_tac, by scalar_tac⟩
  · have step := next_inv next
    have ne : i.val ≠ j.val := fun e => same (by scalar_tac)
    exact edges_ok a b j lt k (by omega) go
termination_by j.val - i.val
decreasing_by omega

structure Simulation (src dst : Slice T) (m : Slice Usize) : Prop where
  root : m.val[0]? = some 0#usize
  size : m.val.length = src.val.length
  nonempty : src.val ≠ []
  rows : ∀ i : Usize, i.val < src.val.length → ∃ a b j,
    src.val[i.val]? = some a ∧ m.val[i.val]? = some j ∧ dst.val[j.val]? = some b ∧
    v.output a = v.output b ∧ ∀ k, k < v.width → SameEdge v m a b k

private theorem rows_ok (j : Usize) (lt : j.val < src.val.length)
    (i : Usize) (lo : i.val ≤ j.val)
    (pass : simulation.check_loop (reader v) src dst m i = .ok true) :
    ∃ a b t, src.val[j.val]? = some a ∧ m.val[j.val]? = some t ∧ dst.val[t.val]? = some b ∧
      v.output a = v.output b ∧ ∀ k, k < v.width → SameEdge v m a b k := by
  have inside : i < src.len := by simp; omega
  rw [simulation.check_loop.eq_def] at pass
  dsimp only at pass
  rw [ite_eq_left inside] at pass
  obtain ⟨a,src_i,h⟩ := bind_inv pass
  obtain ⟨t,map_i,h⟩ := bind_inv h
  obtain ⟨b,dst_t,h⟩ := bind_inv h
  obtain ⟨value,eq,h⟩ := bind_inv h
  cases value with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨check,edges,h⟩ := bind_inv h
    cases check with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨k,next,go⟩ := bind_inv h
      by_cases same : i = j
      · subst i
        have output : v.output a = v.output b := by simpa [reader] using eq
        exact ⟨a,b,t,read_inv src_i, read_inv map_i, read_inv dst_t, output,
          fun col bound => edges_ok v a b col bound 0#usize (by simp) edges⟩
      · have step := next_inv next
        have ne : i.val ≠ j.val := fun e => same (by scalar_tac)
        exact rows_ok j lt k (by omega) go
termination_by j.val - i.val
decreasing_by omega

theorem check_sound (pass : simulation.check (reader v) src dst m = .ok true) :
    Simulation v src dst m := by
  unfold simulation.check at pass
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq, Slice.length,
    List.length_eq_zero_iff] at pass
  split at pass
  · simp at pass
  rename_i nonempty
  split at pass
  · simp at pass
  rename_i eq
  have len : m.val.length = src.val.length := by
    simpa using eq
  obtain ⟨i,read,h⟩ := bind_inv pass
  split at h
  · simp at h
  rename_i zero
  have root : i = 0#usize := by simp at zero; scalar_tac
  subst i
  exact ⟨read_inv read, len, nonempty, fun j lt => rows_ok v j lt 0#usize (by simp) h⟩

/-- Keep the edge labels in order. Any interpretation of the programs,
    including parallel updates at consecutive path offsets, observes the
    identical trace on both sides. An invalid state is a separate failure. -/
def trace (g : Slice T) (q : Usize) : List Usize → Option (List Usize × Y)
  | [] => g.val[q.val]?.map (fun a => ([], v.output a))
  | k :: ks => do
    let a ← g.val[q.val]?
    let (next, op) := v.edge a k
    let (ops, y) ← trace g next ks
    return (op :: ops, y)

omit [DecidableEq Y] in
private theorem follow (sim : Simulation v src dst m)
    (q r : Usize) (mapped : m.val[q.val]? = some r)
    (ks : List Usize) (valid : ∀ k ∈ ks, k < v.width) :
    ∃ result, trace v src q ks = some result ∧ trace v dst r ks = some result := by
  induction ks generalizing q r with
  | nil =>
    have bound : q.val < m.val.length := (List.getElem?_eq_some_iff.mp mapped).choose
    obtain ⟨a,b,j,ha,hm,hb,eq,_⟩ := sim.rows q (by rwa [← sim.size])
    have jr := Option.some.inj (hm.symm.trans mapped)
    subst j
    exact ⟨([],v.output b), by simp [trace, ha, eq], by simp [trace, hb]⟩
  | cons k ks ih =>
    have bound : q.val < m.val.length := (List.getElem?_eq_some_iff.mp mapped).choose
    obtain ⟨a,b,j,ha,hm,hb,_,hs⟩ := sim.rows q (by rwa [← sim.size])
    have jr := Option.some.inj (hm.symm.trans mapped)
    subst j
    obtain ⟨op,more⟩ := hs k (valid k (by simp))
    obtain ⟨⟨ops,y⟩,left,right⟩ := ih _ _ more (fun c h => valid c (by simp [h]))
    refine ⟨((v.edge b k).2 :: ops, y), ?_, ?_⟩
    · cases ea : v.edge a k
      simp [ea] at op left
      simp [trace, ha, ea, left, op]
    · cases eb : v.edge b k
      simp [eb] at right
      simp [trace, hb, eb, right]

/-- One theorem for all DFA minimizations, prefix products, and tagged
    control quotients accepted by the extracted production check. -/
theorem all_paths (pass : simulation.check (reader v) src dst m = .ok true)
    (ks : List Usize) (valid : ∀ k ∈ ks, k < v.width) :
    ∃ result, trace v src 0#usize ks = some result ∧ trace v dst 0#usize ks = some result := by
  have sim := check_sound v pass
  exact follow v sim 0#usize 0#usize sim.root _ valid

end GateStudy.ControlProof

#print axioms GateStudy.ControlProof.check_sound
#print axioms GateStudy.ControlProof.all_paths
