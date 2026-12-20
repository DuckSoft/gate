import Emit.BranchProof

open Aeneas Aeneas.Std Aeneas.Std.WP
open GateStudy.Spec GateStudy.TDFA GateStudy.HandoffProof GateStudy.BranchProof
namespace GateStudy.RegisterProof

def Reads (size : Nat) (src : List Source) : Prop :=
  ∀ v ∈ src, fits size v = true

def Safe (size : Nat) (ws : MovesProof.Writes) : Prop :=
  ws.Pairwise (fun x y => x.1 < y.1) ∧ ∀ x ∈ ws, x.1 < size ∧ fits size x.2 = true

variable {size count : Nat}

theorem widen {v : Source} (h : count ≤ size) (ok : fits count v) :
    fits size v := by
  cases v <;> simp [fits] at *; omega

theorem sparse (xs : List Source) (j : Nat) (ok : Reads size xs) :
    ∀ x ∈ MovesProof.sparse j xs, fits size x.2 = true := by
  induction xs generalizing j with
  | nil => simp [MovesProof.sparse]
  | cons v vs ih =>
    intro x mem
    rw [MovesProof.sparse,List.mem_append] at mem
    rcases mem with first|rest
    · split at first
      · contradiction
      · simp only [List.mem_singleton] at first
        subst x
        exact ok v List.mem_cons_self
    · exact ih (j+1) (fun v hv => ok v (List.mem_cons_of_mem _ hv)) x rest

theorem command {e : Edge} {c : Command} (compiled : Compiled e c)
    (len : e.moves.length ≤ size) (readable : Reads size e.moves) :
    Safe size (writes c) := by
  cases compiled with
  | skip => simp [Safe,writes]
  | assign op src ws lower =>
    have bounds := MovesProof.lower_correct op
    rw [lower,spec_ok] at bounds
    have actual := MovesProof.loop_correct MovesProof.traceWrites id (by intros; rfl)
      op [] 0#usize op.val (by simp)
    change spec (moves.lower MovesProof.traceWrites op []) (fun result => result = [] ++ MovesProof.sparse 0 (op.val.map MovesProof.decode)) at actual
    rw [lower,spec_ok] at actual
    simp only [List.nil_append] at actual
    rw [src] at len readable
    rw [List.length_map] at len
    refine ⟨bounds.1,fun x hx => ⟨Nat.lt_of_lt_of_le (bounds.2.1 x hx) len,?_⟩⟩
    rw [actual] at hx
    exact sparse _ 0 readable x hx

variable {L : Type} {code : Code L} {g : Machine} {groups : _root_.Array Nat}

def Capacity (g : Machine) (size : Nat) := ∀ r ∈ g, r.count ≤ size

theorem rowBounds (valid : wellFormed groups g) (cap : Capacity g size) (i : Nat) :
    Reads size (row g i).values ∧ ∀ k,
      (edge g i k).moves.length ≤ size ∧ Reads size (edge g i k).moves := by
  simp only [wellFormed,Bool.and_eq_true,Array.all_eq_true] at valid
  by_cases inside : i < g.size
  · have facts := valid.2 i inside
    have width := cap _ (Array.getElem_mem inside)
    have eq : row g i = g[i] := by simp [row,inside]
    constructor
    · rw [eq]
      exact fun x hx => widen width (List.all_eq_true.mp facts.1.1.2 x hx)
    · intro k
      rw [edge,eq]
      by_cases hk : k < g[i].edges.size
      · simp only [Array.getElem?_eq_getElem hk,Option.getD_some]
        have f := facts.2 k hk
        refine ⟨?_,fun x hx => widen width (List.all_eq_true.mp f.2 x hx)⟩
        rw [beq_iff_eq.mp f.1.2]
        have dest := decide_eq_true_eq.mp f.1.1
        simp only [row,Array.getElem?_eq_getElem dest,Option.getD_some]
        exact cap _ (Array.getElem_mem dest)
      · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hk),Reads]
  · have eq : row g i = ⟨0,none,[],#[]⟩ := by
      rw [row,Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
      rfl
    simp [edge,eq,Reads]

theorem exitReads (valid : wellFormed groups g) (cap : Capacity g size)
    (layout : Layout code g) (l : L) : Reads size (code.exit l).values := by
  rw [(layout.output l).2]
  exact (rowBounds valid cap _).1

theorem transition (valid : wellFormed groups g) (cap : Capacity g size)
    (layout : Layout code g) (l : L) (live : code.terminal l = false)
    (b : UInt8) (ok : Path.graphic b) :
    Safe size (writes (code.command l (b.toNat - 33))) := by
  simp [Path.graphic,UInt8.le_iff_toNat_le] at ok
  have facts := (rowBounds valid cap (layout.base l)).2 (b.toNat - 33)
  exact command (layout.branch l live (b.toNat - 33) (by omega)).2 facts.1 facts.2

/-- Follow only addresses, operations and exits actually taken. This
    checks all register reads even when the resulting value is dead. -/
def tableSafe (size : Nat) (t : PackedProof.Table) (s : Nat) : Path.Bytes → Prop
  | [] => ∃ r, t.endRow s = some r ∧ Reads size r.values
  | b :: bs =>
    if s < t.count then
      ∃ dest cmd, t.byte s b = some (dest,cmd) ∧ Safe size (writes cmd) ∧ tableSafe size t dest bs
    else ∃ r, t.result s = some r ∧ Reads size r.values

variable {t : PackedProof.Table} {path : Path.Bytes}

theorem packed (valid : wellFormed groups g) (cap : Capacity g size) (layout : Layout code g)
    (pack : PackedProof.Packing code t) (l : L) (entry : pack.isTable l)
    (graphic : path.all Path.graphic) : tableSafe size t (pack.address l) path := by
  induction path generalizing l with
  | nil =>
    obtain ⟨r,hit,_,values⟩ := pack.output l entry
    exact ⟨r,hit,values.symm ▸ exitReads valid cap layout l⟩
  | cons b bs ih =>
    rw [tableSafe]
    split
    · rename_i inside
      have live : code.terminal l = false := by
        simpa using mt (pack.terminal l entry).mpr (Nat.not_le.mpr inside)
      obtain ⟨hb,tail⟩ := Bool.and_eq_true_iff.mp graphic
      obtain ⟨next,cell⟩ := pack.cell l entry inside b hb
      exact ⟨_,_,cell,transition valid cap layout l live b hb,ih _ next tail⟩
    · rename_i outside
      obtain ⟨r,hit,_,values⟩ := pack.output l entry
      simp [PackedProof.Table.endRow,outside] at hit
      exact ⟨r,hit,values.symm ▸ exitReads valid cap layout l⟩

def checked (p : Program) (body : Body) (path : Path.Bytes) : Prop :=
  match resolve p body with
  | none | some .again | some (.jump _) => False
  | some (.table addr) => ∃ t, p.table = some t ∧ tableSafe p.size t addr path
  | some (.done r) => Reads p.size r.2
  | some (.test loops r arms) =>
    match path with
    | [] => Reads p.size r.2
    | b::bs =>
      let (ws,next) := pick b.toNat arms
      (!loops && repeats next) = false ∧ Safe p.size ws ∧
        checked p (advance (.test loops r arms) next) bs

theorem branch {p : Program} {a : NativeProof.Mixed code t} {link : Nat → L → Prop}
    (valid : wellFormed groups g) (cap : Capacity g p.size) (layout : Layout code g)
    (labels : Labels a p link) {l : L} {expr : Body}
    (ready : Ready a p link l expr) (graphic : path.all Path.graphic) :
    checked p expr path := by
  induction path generalizing expr l with
  | nil =>
    obtain ⟨body,hit,node⟩ := ready
    rw [checked,hit]
    cases node with
    | done => exact exitReads valid cap layout l
    | test => exact exitReads valid cap layout l
    | table mode found =>
      exact ⟨_,found,packed valid cap layout a.pack l ((a.domain l).mp mode) graphic⟩
  | cons b bs ih =>
    obtain ⟨body,hit,node⟩ := ready
    rw [checked,hit]
    cases node with
    | done => exact exitReads valid cap layout l
    | table mode found =>
      exact ⟨_,found,packed valid cap layout a.pack l ((a.domain l).mp mode) graphic⟩
    | @test l loops arms native live cases =>
      obtain ⟨hb,tail⟩ := Bool.and_eq_true_iff.mp graphic
      obtain ⟨same,move⟩ := picked cases b.toNat
      obtain ⟨ok,next⟩ := resume labels (Node.test native live cases) move
      rw [a.choice l native live b hb] at same
      have safe : Safe p.size (pick b.toNat arms).1 := by
        rw [same]
        exact transition valid cap layout l live b hb
      exact ⟨ok,safe,ih next tail⟩

end GateStudy.RegisterProof
#print axioms GateStudy.RegisterProof.command
#print axioms GateStudy.RegisterProof.packed
#print axioms GateStudy.RegisterProof.branch
