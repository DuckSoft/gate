import TDFA.Bank

/- A materialized host graph can drop a pattern permanently once it
   cannot win. Only the eventual winner needs a tracker along the whole path.
   All checks on the graph are local to a single row or transition. -/
namespace GateStudy.TDFA.Tracking
open Spec Spec.Path Spec.Regex Ordered

structure Label (r : Program) where
  start : Bool
  control : Control (PC r)
  base : Nat

variable {w : Nat}

/-- One tracker in a host-wide graph. Every winning row has this tracker,
    and every predecessor of a tracked row has it too. This weaker condition
    suffices even if the liveness algorithm retains extra patterns. -/
structure Tracks (g : Machine) (id : Nat) (r : Program) (slots : Fin w → Nat) where
  label : Nat → Option (Label r)
  root : ∀ l, label 0 = some l → l.start = true ∧ l.control = ⟨[],false⟩
  finish : ∀ q, (row g q).winner = some id → ∃ l t, label q = some l ∧
    (symbolic r slots l.start none (load l.base w l.control)).saved = some t ∧
    (row g q).values = List.ofFn t
  step : ∀ q (b : UInt8), graphic b →
    let e := edge g q (b.toNat - 33)
    ∀ dst, label e.target = some dst → ∃ src, label q = some src ∧
      let out := symbolic r slots src.start (some b) (load src.base w src.control)
      dst.start = false ∧ dst.control = shape out ∧
      ∃ pre post, dst.base = pre.length ∧ e.moves = pre ++ flatten out ++ post

variable {g : Machine} {id : Nat} {r : Program} {slots : Fin w → Nat}

private theorem tracked (h : Tracks g id r slots)
    (q pos : Nat) (bank : Bank) (p : Bytes) (valid : p.all graphic)
    (winner : (TDFA.runFrom g q bank pos p).1 = some id) :
    ∃ l, h.label q = some l := by
  induction p generalizing q bank pos with
  | nil =>
    obtain ⟨l,_,tag,_⟩ := h.finish q winner
    exact ⟨l,tag⟩
  | cons b bs ih =>
    rw [TDFA.runFrom] at winner
    obtain ⟨visible,tail⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨dst,atDst⟩ := ih _ _ _ tail winner
    obtain ⟨src,atSrc,_⟩ := h.step q b visible dst atDst
    exact ⟨src,atSrc⟩

private theorem follow (h : Tracks g id r slots)
    (q pos : Nat) (bank : Bank) (p : Bytes) (valid : p.all graphic)
    (winner : (TDFA.runFrom g q bank pos p).1 = some id)
    (l : Label r) (at_q : h.label q = some l) (start : l.start = decide (pos = 0))
    (f : Frontier (PC r) Tags)
    (rep : (load l.base w l.control).map (substitute bank pos) = f.map (select slots)) :
    some ((TDFA.runFrom g q bank pos p).2.map offset) =
      (Ordered.scan r pos p f).map (fun t => List.ofFn (select slots t)) := by
  induction p generalizing q bank pos l f with
  | nil =>
    obtain ⟨a,t,tag,saved,values⟩ := h.finish q winner
    have eq := Option.some.inj (tag.symm.trans at_q)
    subst a
    have out := congrArg Frontier.saved (symbolic_correct r slots bank pos [] _ _ rep)
    rw [← start] at out
    simp only [Frontier.map,List.head?_nil,saved,Option.map_some] at out
    rw [TDFA.runFrom,TDFA.finish,values,Ordered.scan]
    cases e : (Ordered.step r pos [] f).saved with
    | none => simp [e] at out
    | some t' =>
      rw [e,Option.map_some] at out
      simp only [Option.map_some, List.map_ofFn]
      exact congrArg (fun vals => some (List.ofFn vals)) (Option.some.inj out)
  | cons b bs ih =>
    rw [TDFA.runFrom] at winner ⊢
    obtain ⟨visible,tail⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨dst,to⟩ := tracked h _ _ _ _ tail winner
    obtain ⟨src,atSrc,more,ctrl,pre,post,base,moves⟩ := h.step q b visible dst to
    have eq := Option.some.inj (atSrc.symm.trans at_q)
    subst src
    rw [Ordered.scan]
    apply ih _ _ _ tail winner dst to (by simp [more])
    have out := symbolic_correct r slots bank pos (b::bs) _ _ rep
    rw [← start] at out
    refine Eq.trans ?_ out
    rw [ctrl,base]
    apply reload
    let e := edge g q (b.toNat - 33)
    change Stored bank pos (transfer ⟨e.target, (edge g q (b.toNat - 33)).moves⟩ bank pos) _ _
    rw [moves]
    exact transfer_stores _ _ _ pre _ post

/-- Local interning equations imply capture correctness for arbitrary
    finite paths. The winning pattern can change throughout a path. -/
theorem captures (h : Tracks g id r slots) (p : Bytes) (valid : p.all graphic)
    (winner : (run g p).1 = some id) :
    some ((run g p).2.map offset) =
      (Regex.search r p).map (fun t => List.ofFn (select slots t)) := by
  obtain ⟨l,atRoot⟩ := tracked h 0 0 (fun _ => 0) p valid winner
  obtain ⟨start,init⟩ := h.root l atRoot
  rw [← search_correct]
  apply follow h _ _ _ _ valid winner l atRoot start
  rw [init]
  rfl

end GateStudy.TDFA.Tracking
