import Frontend.SubsetProof
import Frontend.ActivityProof

open Aeneas Aeneas.Std
open GateStudy.PruningProof GateStudy.SubsetProof
namespace GateStudy.TableProof

/-- A row in the subset construction is keyed by both its retained
    nodes and whether the path is still empty. -/
structure Table (size : Nat) where
  root : Fin size
  start : Fin size → Bool
  active : Fin size → Nodes Usize
  next : Fin size → Fin 128 → Fin size

def mask (b : Fin 128) : U128 := UScalar.ofNatCore (2 ^ b.val) (by
  change 2 ^ b.val < 2 ^ 128
  exact Nat.pow_lt_pow_right (by decide) b.isLt)

variable {size : Nat} {g : ClosureProof.Graph} {view : View Usize} {t : Table size}

/-- Cut and activity data at the point where a subset is interned. -/
structure Cut (view : View Usize) (before after : Nodes Usize) where
  summary : Slice pruning.Activity
  cut : Option Usize
  owners : ActivityProof.Owners
  layout : ActivityProof.view owners = view
  active : Slice Usize
  read : nodes active.val = before
  empty : ActivityProof.States
  blank : ActivityProof.Blank owners empty
  scan : pruning.summarize owners active empty = .ok summary
  chosen : pruning.dominator summary = .ok cut
  filtered : ActivityProof.retained owners before summary cut = after

theorem Cut.flags {before after : Nodes Usize} (c : Cut view before after) :
    Summary view before c.summary := by
  have h : Summary (ActivityProof.view c.owners) (nodes c.active.val) c.summary :=
    ActivityProof.summary_correct c.active c.blank c.scan
  rw [c.layout,c.read] at h
  exact h

theorem Cut.stored {before after : Nodes Usize} (c : Cut view before after) :
    prune view before c.summary c.cut = after := by
  have flags := c.flags
  have stored := c.filtered
  have eq := ActivityProof.retain_correct c.cut (o := c.owners) (s := c.summary)
    (xs := before) (by rw [c.layout]; exact flags)
  rw [eq,c.layout] at stored
  exact stored

structure Initial (g : ClosureProof.Graph) (view : View Usize) (t : Table size) where
  out : Nodes Usize
  close : CloseRun g true false (nodes [0#usize]) out
  cut : Cut view out (t.active t.root)
  first : t.start t.root = true

structure Cell (g : ClosureProof.Graph) (view : View Usize) (t : Table size)
    (q : Fin size) (b : Fin 128) where
  out : Nodes Usize
  scan : MoveRun g (mask b) (t.active q) out
  cut : Cut view out (t.active (t.next q b))
  later : t.start (t.next q b) = false

def state (t : Table size) (p : List (Fin 128)) := p.foldl t.next t.root

theorem walk (init : Initial g view t) (cell : ∀ q b, Cell g view t q b)
    (p : List (Fin 128)) :
    t.start (state t p) = p.isEmpty ∧ Run g view (p.map mask) (t.active (state t p)) := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨init.first,?_⟩
    exact init.cut.stored ▸ Run.start init.close init.cut.flags init.cut.chosen
  | append_singleton p b ih =>
    have c := cell (state t p) b
    have st : state t (p ++ [b]) = t.next (state t p) b := by simp [state]
    rw [st,List.map_append]
    refine ⟨by simpa using c.later,?_⟩
    exact c.cut.stored ▸ Run.next ih.2 (by simp [mask]) c.scan c.cut.flags c.cut.chosen

#print axioms walk
end GateStudy.TableProof
