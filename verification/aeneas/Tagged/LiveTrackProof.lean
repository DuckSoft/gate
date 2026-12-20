import TDFA.Anchor
import Tagged.WalkClosure
import Tagged.ReuseProof
import Tagged.LiveOrderProof
import TDFA.Pairing

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.ControlProof
open GateStudy.TDFA GateStudy.TDFA.Tracking GateStudy.TDFA.Ordered
open GateStudy.LiveProof GateStudy.LiveSetProof

namespace GateStudy.LiveTrackProof

variable {B E S T : Type} {inst : live.Budget B E} {pred sets : Rows}
  {jobs : List Job} {v : View S (Option U32)} {w : View T (Option U32)}
  {src : Slice S} {dst : Slice T} {m : Slice Usize} {g : Machine}
  {id : Usize} {r : Regex.Program} {width : Nat} {slots : Fin width → Nat}

/-- The tagged projection reads the same row numbers, destinations and
    winners as the materialized graph. It does not read any operands. -/
structure Layout (v : View S (Option U32)) (src : Slice S) (g : Machine) : Prop where
  winner : ∀ (q : Usize) a, src.val[q.val]? = some a →
    (row g q.val).winner = (v.output a).map (fun i => i.val)
  step : ∀ (q : Usize) a, src.val[q.val]? = some a → ∀ k : Usize, k.val < 94 →
    (edge g q.val k.val).target = (v.edge a k).1.val

def Present (sets : Rows) (m : Slice Usize) (id : Usize) (q : Nat) : Prop :=
  ∃ base, m.val[q]? = some base ∧ id ∈ contents sets base

structure Projection (v : View S (Option U32)) (w : View T (Option U32))
    (src : Slice S) (dst : Slice T) (m : Slice Usize) (g : Machine) : Prop where
  check : simulation.check (reader 94#usize v (DfaProof.graphicView w)) src dst m = .ok true
  graph : Layout v src g
  size : g.size = src.val.length

structure Jobs (inst : live.Budget B E) (pred sets : Rows) (jobs : List Job)
    (w : View T (Option U32)) (dst : Slice T) (id : Usize) : Prop where
  log : Calls inst pred jobs sets
  ends : ∀ (q : Usize) a, dst.val[q.val]? = some a →
    (w.output a).map UScalar.val = some id.val →
      ∃ j ∈ jobs, j.1 = id ∧ q ∈ j.2.val
  predEdge : ∀ (q : Usize) a, dst.val[q.val]? = some a → ∀ k : Usize, k < 94#usize →
    Step pred ((DfaProof.graphicView w).edge a k).1 q

private theorem lookup (p : Projection v w src dst m g) {q : Nat} (bound : q < g.size) :
    ∃ j b, m.val[q]? = some j ∧ dst.val[j.val]? = some b ∧
      (row g q).winner = (w.output b).map UScalar.val ∧
      ∀ k : Usize, k < 94#usize →
        m.val[(edge g q k.val).target]? = some ((DfaProof.graphicView w).edge b k).1 := by
  rw [p.size] at bound
  let i := Usize.ofNatCore q (by have h := src.property; simp [Usize.max,Usize.numBits,UScalarTy.numBits] at h ⊢; omega)
  have eq : i.val = q := by simp [i]
  have sim := check_sound _ _ _ p.check
  obtain ⟨a,b,j,ha,hm,hb,out,edges⟩ := sim.rows i (by rwa [eq])
  rw [← eq]
  refine ⟨j,b,hm,hb,(p.graph.winner i a ha).trans (congrArg (Option.map UScalar.val) out),?_⟩
  intro k hk
  rw [p.graph.step i a ha k (by scalar_tac)]
  exact (edges k hk).2

theorem at_finish (p : Projection v w src dst m g) (j : Jobs inst pred sets jobs w dst id)
    (q : Nat) (winner : (row g q).winner = some id.val) : Present sets m id q := by
  have inside : q < g.size := by
    by_contra no
    have none : g[q]? = none := Array.getElem?_eq_none (by omega)
    unfold row at winner
    rw [none] at winner
    contradiction
  obtain ⟨base,b,atBase,read,h,_⟩ := lookup p inside
  obtain ⟨job,mem,eq,seed⟩ := j.ends base b read (h.symm.trans winner)
  exact ⟨base,atBase,(members j.log base id).mpr ⟨job,mem,eq,.seed seed⟩⟩

theorem before_step (p : Projection v w src dst m g) (j : Jobs inst pred sets jobs w dst id)
    (q : Nat) (b : UInt8) (hb : Path.graphic b)
    (next : Present sets m id (edge g q (b.toNat-33)).target) : Present sets m id q := by
  by_cases inside : q < g.size
  · obtain ⟨base,a,atBase,read,_,edges⟩ := lookup p inside
    have bound : column 33 b < 94#usize := by
      simp [Path.graphic,UInt8.le_iff_toNat_le] at hb
      simp [column]; omega
    obtain ⟨target,atNext,mem⟩ := next
    have edgeEq := edges _ bound
    simp only [column,Usize.ofNatCore_val_eq] at edgeEq
    have eq := Option.some.inj (atNext.symm.trans edgeEq)
    obtain ⟨job,hit,label,reach⟩ := (members j.log target id).mp mem
    exact ⟨base,atBase,(members j.log base id).mpr
      ⟨job,hit,label,.step (eq ▸ reach) (j.predEdge base a read _ bound)⟩⟩
  · have none : g[q]? = none := Array.getElem?_eq_none (by omega)
    unfold edge row at next
    rw [none] at next
    exact next

def position (sets : Rows) (m : Slice Usize) (id : Usize) (q : Nat) : Nat :=
  ((m.val[q]?).map (contents sets) |>.getD []).idxOf id

theorem cursor (p : Projection v w src dst m g) (j : Jobs inst pred sets jobs w dst id)
    (q : Nat) (bound : q < g.size) (b : UInt8) (hb : Path.graphic b)
    (base target : Usize) (here : m.val[q]? = some base)
    (there : m.val[(edge g q (b.toNat-33)).target]? = some target)
    (source : Slice Usize) (actual : source.val = contents sets base) :
    LiveOrderProof.Aligned source 0#usize (contents sets target) := by
  obtain ⟨i,a,hi,read,_,edges⟩ := lookup p bound
  have hbase := Option.some.inj (hi.symm.trans here)
  subst base
  have small : column 33 b < 94#usize := by
    simp [Path.graphic,UInt8.le_iff_toNat_le] at hb
    simp [column]; omega
  have step := edges _ small
  simp only [column,Usize.ofNatCore_val_eq] at step
  have eq := Option.some.inj (there.symm.trans step)
  apply LiveOrderProof.align j.log i target _ _ actual
  rw [eq]
  exact j.predEdge i a read _ small

/-- The builder must supply the actual search data only for IDs present
    in a live list. Backward closure and coverage of winners are derived. -/
structure Lane (sets : Rows) (m : Slice Usize) (id : Usize)
    (r : Regex.Program) (slots : Fin width → Nat) (g : Machine) where
  program : WalkProgram.Tracker r slots
  anchored : Bool
  restart : anchored = true → Anchor.Anchored r
  label : ∀ q, Present sets m id q → Label r
  key : Nat → List Layout.Block
  offset : ∀ q h, (label q h).base = Layout.base (key q) (position sets m id q)
  root : ∀ h, (label 0 h).start = true ∧ (label 0 h).control = ⟨[],false⟩
  finish : ∀ q h, (row g q).winner = some id.val →
    let l := label q h
    ∃ out, Nonempty (WalkClosure.Call r slots program anchored l.start none
      (load l.base width l.control) out) ∧
      out.saved = true ∧ (row g q).values = out.transfer.val.map MovesProof.decode
  step : ∀ q (b : UInt8), Path.graphic b →
    let e := edge g q (b.toNat - 33)
    ∀ h h', let src := label q h
            let dst := label e.target h'
            let f := load src.base width src.control
            ∃ first, ReuseProof.Shared r slots anchored src.start f first b ∧
              ∃ out, Nonempty (WalkClosure.Call r slots program anchored src.start (some first) f out) ∧
              dst.start = false ∧ dst.control = WalkClosure.control out ∧
              ∃ (parts : List Layout.Part) (part : Layout.Part),
                parts[position sets m id e.target]? = some part ∧
                part.values = out.transfer.val.map MovesProof.decode ∧
                key e.target = parts.map Layout.Part.key ∧
                e.moves = parts.flatMap Layout.Part.values

noncomputable def tracker (p : Projection v w src dst m g)
    (j : Jobs inst pred sets jobs w dst id) (data : Lane sets m id r slots g) :
    Tracks g id.val r slots := by
  classical
  refine ⟨fun q => if h : Present sets m id q then some (data.label q h) else none,?_,?_,?_⟩
  · intro l atRoot
    split at atRoot
    · rename_i h
      obtain rfl := Option.some.inj atRoot
      exact data.root h
    · contradiction
  · intro q winner
    have live := at_finish p j q winner
    obtain ⟨o,⟨call⟩,bit,values⟩ := data.finish q live winner
    obtain ⟨control,transfer⟩ := WalkClosure.exact_output call
    rw [transfer] at values
    have same := congrArg Control.saved control
    simp only [WalkClosure.control,shape] at same
    rw [same] at bit
    obtain ⟨t,saved,eq⟩ := Layout.finish r slots _ _ _ bit
    rw [eq] at values
    rw [Stack.execute_correct r slots _ _ _ _ (fun h _ => Anchor.silent (data.restart h) slots _)] at saved
    exact ⟨_,t,dite_eq_left live,saved,values⟩
  · intro q b hb e dest atDest
    split at atDest
    · rename_i h
      obtain rfl := Option.some.inj atDest
      have prior := before_step p j q b hb h
      obtain ⟨first,shared,o,⟨call⟩,start,control,parts,part,atIndex,values,key,moves⟩ :=
        data.step q b hb prior h
      have result := WalkClosure.exact_output call
      rw [← shared.same] at result
      simp only [Stack.execute_correct r slots data.anchored _ _ _ (fun h _ => Anchor.silent (data.restart h) slots _)] at result
      rw [result.1] at control
      obtain ⟨pre,post,off,flat⟩ := Layout.locate parts _ _ atIndex _ key
      rw [values,result.2] at flat
      exact ⟨_,dite_eq_left prior,start,control,pre,post,
        (data.offset _ h).trans off,moves.trans flat⟩
    · contradiction

/-- One analysis of the minimized DFA is shared by every tracker. -/
structure Analysis (w : View T (Option U32)) (dst : Slice T) where
  Budget : Type
  Error : Type
  inst : live.Budget Budget Error
  pred : Rows
  sets : Rows
  jobs : List Job
  ends : Rows
  plans : PlanGroups.Table
  scan : ReverseProof.Scan w dst.val pred ends
  schedule : Schedule inst pred (PlanGroups.used plans) ends.val jobs sets

def Analysis.Covers (a : Analysis w dst) (m : Slice Usize) (g : Machine)
    (i : Nat) : Routing.Matcher → Prop
  | .pattern prog (x::xs) =>
    ∃ id : Usize, id.val = i ∧
      Nonempty (Lane a.sets m id prog (endpoints (x::xs)).get g)
  | _ => EmptyAt g (some i)

theorem Analysis.labelled (a : Analysis w dst) (p : Projection v w src dst m g)
    {i : Nat} {pat : Routing.Matcher} (covers : a.Covers m g i pat)
    (active : pat.groups ≠ [] → PlanGroups.used a.plans i) :
    Labelled g i pat := by
  cases pat with
  | exact | prefixPath => exact covers
  | pattern prog gs =>
    cases gs with
    | nil => exact covers
    | cons x xs =>
      obtain ⟨id,rfl,⟨data⟩⟩ := covers
      refine ⟨tracker p (inst := a.inst) (jobs := a.jobs) (pred := a.pred)
        ⟨a.schedule.calls.1,?_,fun q b h => (ReverseProof.coverage a.scan q b h).1⟩ data⟩
      intro q b h win
      obtain ⟨j,m,eq,mem⟩ := seeds a.scan a.schedule q b h _ win (active (by simp [Routing.Matcher.groups]))
      exact ⟨j,m,UScalar.eq_of_val_eq eq,mem⟩

#print axioms at_finish
#print axioms before_step
#print axioms cursor
#print axioms tracker
#print axioms Analysis.labelled
end GateStudy.LiveTrackProof
