import Tagged.TaggedProof
import Tagged.ProjectionProof
import Tagged.GraphModel
import Contract.Framework

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.TDFA GateStudy.Loops
open GateStudy.ProjectionProof GateStudy.GraphModel
namespace GateStudy.ReductionProof

/-- Row identities are unchanged during compaction and sharing. Every
    outgoing register program passes the Rust projection check. -/
structure Project (g h : Machine) where
  layout : Nat → Layout
  root : 0 < g.size
  initial : Related (layout 0) (fun _ => 0) (fun _ => 0)
  winner : ∀ q, q < g.size → (row g q).winner = (row h q).winner
  finish : ∀ q, q < g.size → ∃ left right : List moves.Source,
    (row g q).values = left.map MovesProof.decode ∧
    (row h q).values = right.map MovesProof.decode ∧
    List.Forall₂ (fun x y => moves.rename (layout q) x = .ok (some y)) left right
  cell : ∀ q, q < g.size → ∀ k, k < 94 →
    let a := edge g q k
    let b := edge h q k
    a.target < g.size ∧ a.target = b.target ∧
      ∃ old new : Program, a.moves = old.val.map MovesProof.decode ∧
        b.moves = new.val.map MovesProof.decode ∧
        moves.projection (layout q) (layout a.target) old new = .ok true

variable {g h : Machine}

private theorem apply_op {e : Edge} {op : Program}
    (eq : e.moves = op.val.map MovesProof.decode) (bank : Bank) (pos : Nat) :
    transfer e bank pos = update op bank pos := by
  funext i
  simp only [transfer, move, eq, update]

private theorem project_path (f : Project g h) (q : Nat) (valid : q < g.size)
    (a b : Bank) (rel : Related (f.layout q) a b) (pos : Nat) (p : Path.Bytes)
    (ok : p.all Path.graphic) :
    runFrom g q a pos p = runFrom h q b pos p := by
  induction p generalizing a b pos q with
  | nil =>
    obtain ⟨left, right, x, y, rename⟩ := f.finish q valid
    have eq := finish_correct rel pos [] (by trivial) left right rename
    simp only [runFrom, finish, f.winner q valid, x, y, List.map_map]
    exact Prod.ext rfl (by simpa [ProjectionProof.run, Function.comp_def] using eq)
  | cons c cs ih =>
    obtain ⟨graphic, tail⟩ := Bool.and_eq_true_iff.mp ok
    have bound : c.toNat - 33 < 94 := by
      simp [Path.graphic, UInt8.le_iff_toNat_le] at graphic
      omega
    obtain ⟨lt, target, old, new, x, y, pass⟩ := f.cell q valid _ bound
    rw [runFrom, runFrom, ← target, apply_op x, apply_op y]
    exact ih _ lt _ _ (projection_correct pass rel pos) _ tail

theorem Project.preserves (f : Project g h) (p : Path.Bytes) (ok : p.all Path.graphic) :
    TDFA.run g p = TDFA.run h p :=
  project_path f 0 f.root _ _ f.initial 0 p ok


/-- Whole-graph projection validation (`moves::graph::check_projection`). -/
abbrev LayoutLookup (L : Type) := core.ops.function.Fn L Usize Layout

def Layouts {L : Type} (reader : LayoutLookup L) (env : L) (f : Nat → Layout) : Prop :=
  ∀ q l, reader.call env q = .ok l → l = f q.val

private theorem same_winner_eq {a b : Option U32}
    (h : moves.graph.same_winner a b = .ok true) : a = b := by
  cases a <;> cases b <;> simp [moves.graph.same_winner] at h ⊢
  exact h

private theorem projected_edge_at
    {L T U : Type}
    {lReader : LayoutLookup L} {lEnv : L} {layouts : Nat → Layout}
    {oReader : Lookup T} {oPool : T} {oldOps : GraphModel.Pool}
    {nReader : Lookup U} {nPool : U} {newOps : GraphModel.Pool}
    (hL : Layouts lReader lEnv layouts)
    (hOld : Programs oReader oPool oldOps)
    (hNew : Programs nReader nPool newOps)
    {rowCount : Usize} {src : Layout} {a b : moves.graph.Row}
    (j : Usize) (lt : j.val < 94) (k : Usize) (lo : k.val ≤ j.val)
    (pass : moves.graph.check_projected_edges_loop lReader oReader nReader
      rowCount src a b lEnv oPool nPool k = .ok true) :
    ∃ ea eb : moves.graph.Edge,
      a.edges.val[j.val]? = some ea ∧
      b.edges.val[j.val]? = some eb ∧
      ea.to.val < rowCount.val ∧
      ea.to = eb.to ∧
      ∃ old new : Program,
        oldOps ea.op = old.val ∧
        newOps eb.op = new.val ∧
        moves.projection src (layouts ea.to.val) old new = .ok true := by
  have inside : k < 94#usize := by simp; omega
  rw [moves.graph.check_projected_edges_loop.eq_def] at pass
  simp only [width_ok, bind_ok, ite_eq_left inside] at pass
  obtain ⟨ea, ha, pass⟩ := bind_inv pass
  obtain ⟨eb, hb, pass⟩ := bind_inv pass
  split at pass
  · simp at pass
  rename_i in_bounds
  split at pass
  · simp at pass
  rename_i same_to
  obtain ⟨dstL, hdst, pass⟩ := bind_inv pass
  obtain ⟨oldP, hold, pass⟩ := bind_inv pass
  obtain ⟨newP, hnew, pass⟩ := bind_inv pass
  obtain ⟨ok, hproj, pass⟩ := bind_inv pass
  cases ok with
  | false => simp at pass
  | true =>
    by_cases same : k = j
    · subst k
      have ha' : a.edges.val[j.val]? = some ea := by
        unfold Aeneas.Std.Array.index_usize at ha
        split at ha <;> simp_all
      have hb' : b.edges.val[j.val]? = some eb := by
        unfold Aeneas.Std.Array.index_usize at hb
        split at hb <;> simp_all
      have hto : ea.to = eb.to := UScalar.eq_of_val_eq (by simpa using same_to)
      have hlt : ea.to.val < rowCount.val := by simp at in_bounds; omega
      have hdl := hL ea.to dstL hdst
      subst dstL
      exact ⟨ea, eb, ha', hb', hlt, hto, oldP, newP, hOld _ _ hold, hNew _ _ hnew, hproj⟩
    · simp only [↓reduceIte] at pass
      obtain ⟨k1, inc, go⟩ := bind_inv pass
      have step := next_inv inc
      have ne : k.val ≠ j.val := fun e => same (by scalar_tac)
      exact projected_edge_at hL hOld hNew j lt k1 (by omega) go
termination_by j.val - k.val
decreasing_by omega

private theorem projected_row_at
    {L T U : Type}
    {lReader : LayoutLookup L} {lEnv : L} {layouts : Nat → Layout}
    {oReader : Lookup T} {oPool : T} {oldOps : GraphModel.Pool}
    {nReader : Lookup U} {nPool : U} {newOps : GraphModel.Pool}
    (hL : Layouts lReader lEnv layouts)
    (hOld : Programs oReader oPool oldOps)
    (hNew : Programs nReader nPool newOps)
    {oldRows newRows : Slice moves.graph.Row}
    (j : Usize) (lt : j.val < oldRows.val.length) (q : Usize) (lo : q.val ≤ j.val)
    (pass : moves.graph.check_projected_rows_loop lReader oReader nReader
      oldRows newRows lEnv oPool nPool q = .ok true) :
    ∃ a b : moves.graph.Row,
      oldRows.val[j.val]? = some a ∧
      newRows.val[j.val]? = some b ∧
      a.finish.winner = b.finish.winner ∧
      List.Forall₂ (fun x y => moves.rename (layouts j.val) x = .ok (some y))
        (alloc.vec.Vec.deref a.finish.values).val
        (alloc.vec.Vec.deref b.finish.values).val ∧
      ∀ k : Usize, k.val < 94 →
        ∃ ea eb : moves.graph.Edge,
          a.edges.val[k.val]? = some ea ∧
          b.edges.val[k.val]? = some eb ∧
          ea.to.val < oldRows.val.length ∧
          ea.to = eb.to ∧
          ∃ old new : Program,
            oldOps ea.op = old.val ∧
            newOps eb.op = new.val ∧
            moves.projection (layouts j.val) (layouts ea.to.val) old new = .ok true := by
  have inside : q < oldRows.len := by simp; omega
  rw [moves.graph.check_projected_rows_loop.eq_def] at pass
  dsimp only at pass
  rw [ite_eq_left inside] at pass
  obtain ⟨a, ha, pass⟩ := bind_inv pass
  obtain ⟨b, hb, pass⟩ := bind_inv pass
  obtain ⟨b1, hwin, pass⟩ := bind_inv pass
  cases b1 with
  | false => simp at pass
  | true =>
    simp only [↓reduceIte] at pass
    obtain ⟨src, hsrc, pass⟩ := bind_inv pass
    obtain ⟨b2, hfin, pass⟩ := bind_inv pass
    cases b2 with
    | false => simp at pass
    | true =>
      simp only [↓reduceIte] at pass
      obtain ⟨b3, hedges, pass⟩ := bind_inv pass
      cases b3 with
      | false => simp at pass
      | true =>
        by_cases same : q = j
        · subst q
          have hsl := hL j src hsrc
          subst src
          refine ⟨a, b, read_inv ha, read_inv hb, same_winner_eq hwin,
            finish_projection_correct hfin, ?_⟩
          intro k hkl
          have := projected_edge_at hL hOld hNew k hkl 0#usize (by simp) hedges
          simpa using this
        · simp only [↓reduceIte] at pass
          obtain ⟨q1, inc, go⟩ := bind_inv pass
          have step := next_inv inc
          have ne : q.val ≠ j.val := fun e => same (by scalar_tac)
          exact projected_row_at hL hOld hNew j lt q1 (by omega) go
termination_by j.val - q.val
decreasing_by omega

private theorem check_projection_unpack
    {L T U : Type}
    {lReader : LayoutLookup L} {lEnv : L} {layouts : Nat → Layout}
    {oReader : Lookup T} {oPool : T}
    {nReader : Lookup U} {nPool : U}
    {oldRows newRows : Slice moves.graph.Row}
    (hL : Layouts lReader lEnv layouts)
    (pass : moves.graph.check_projection lReader oReader nReader
      oldRows newRows lEnv oPool nPool = .ok true) :
    0 < oldRows.val.length ∧
    Related (layouts 0) (fun _ => 0) (fun _ => 0) ∧
    moves.graph.check_projected_rows_loop lReader oReader nReader
      oldRows newRows lEnv oPool nPool 0#usize = .ok true := by
  unfold moves.graph.check_projection at pass
  dsimp only at pass
  obtain ⟨empty, hempty, pass1⟩ := bind_inv pass
  cases empty with
  | true => simp at pass1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at pass1
    split at pass1
    · simp at pass1
    obtain ⟨l0, hl0, pass2⟩ := bind_inv pass1
    obtain ⟨initOk, hinit, pass3⟩ := bind_inv pass2
    cases initOk with
    | false => simp at pass3
    | true =>
      simp only [↓reduceIte] at pass3
      have hlen_pos : 0 < oldRows.val.length := by
        cases h : oldRows.val with
        | nil =>
          simp [core.slice.Slice.is_empty, h] at hempty
        | cons _ _ => simp
      have hl0_eq := hL 0#usize l0 hl0
      subst l0
      exact ⟨hlen_pos, initial_layout_correct hinit, pass3⟩

/-- Soundness of the extracted whole-graph register-projection validator
    `moves::graph::check_projection`: any accepted candidate satisfies `Project`. -/
def check_projection_sound
    {L T U : Type}
    {lReader : LayoutLookup L} {lEnv : L} {layouts : Nat → Layout}
    {oReader : Lookup T} {oPool : T} {oldOps : GraphModel.Pool}
    {nReader : Lookup U} {nPool : U} {newOps : GraphModel.Pool}
    {oldRows newRows : Slice moves.graph.Row}
    (hL : Layouts lReader lEnv layouts)
    (hOld : Programs oReader oPool oldOps)
    (hNew : Programs nReader nPool newOps)
    (pass : moves.graph.check_projection lReader oReader nReader
      oldRows newRows lEnv oPool nPool = .ok true) :
    Project (machine oldOps oldRows) (machine newOps newRows) where
  layout := layouts
  root := by
    have ⟨hlen_pos, _, _⟩ := check_projection_unpack hL pass
    simpa [machine] using hlen_pos
  initial := (check_projection_unpack hL pass).2.1
  winner q hq := by
    have ⟨_, _, hrows⟩ := check_projection_unpack hL pass
    have hq' : q < oldRows.val.length := by simpa [machine] using hq
    let u : Usize := Usize.ofNatCore q (by
      have := oldRows.property
      simp [Usize.max, Usize.numBits, UScalarTy.numBits] at this ⊢
      omega)
    have hu : u.val = q := by simp [u, Usize.ofNatCore_val_eq]
    obtain ⟨a, b, ha, hb, hwin, _, _⟩ :=
      projected_row_at hL hOld hNew u (by omega) 0#usize (by simp) hrows
    rw [hu] at ha hb
    simp [row, machine, translate, ha, hb, hwin]
  finish q hq := by
    have ⟨_, _, hrows⟩ := check_projection_unpack hL pass
    have hq' : q < oldRows.val.length := by simpa [machine] using hq
    let u : Usize := Usize.ofNatCore q (by
      have := oldRows.property
      simp [Usize.max, Usize.numBits, UScalarTy.numBits] at this ⊢
      omega)
    have hu : u.val = q := by simp [u, Usize.ofNatCore_val_eq]
    obtain ⟨a, b, ha, hb, _, hfin, _⟩ :=
      projected_row_at hL hOld hNew u (by omega) 0#usize (by simp) hrows
    rw [hu] at ha hb hfin
    refine ⟨(alloc.vec.Vec.deref a.finish.values).val,
      (alloc.vec.Vec.deref b.finish.values).val, ?_, ?_, hfin⟩
    · simp [row, machine, translate, ha]
    · simp [row, machine, translate, hb]
  cell q hq k hk := by
    have ⟨_, _, hrows⟩ := check_projection_unpack hL pass
    have hq' : q < oldRows.val.length := by simpa [machine] using hq
    let u : Usize := Usize.ofNatCore q (by
      have := oldRows.property
      simp [Usize.max, Usize.numBits, UScalarTy.numBits] at this ⊢
      omega)
    have hu : u.val = q := by simp [u, Usize.ofNatCore_val_eq]
    obtain ⟨a, b, ha, hb, _, _, hedges⟩ :=
      projected_row_at hL hOld hNew u (by omega) 0#usize (by simp) hrows
    let ku : Usize := Usize.ofNatCore k (by
      have := (94#usize).hBounds
      simp [UScalarTy.numBits] at this ⊢
      omega)
    have hku : ku.val = k := by simp [ku, Usize.ofNatCore_val_eq]
    obtain ⟨ea, eb, hea, heb, hto_lt, hto_eq, oldP, newP, hold, hnew, hproj⟩ :=
      hedges ku (by omega)
    rw [hu] at ha hb hproj
    rw [hku] at hea heb
    have ha_edge : edge (machine oldOps oldRows) q k = expand oldOps ea := by
      simp [edge, row, machine, translate, ha, hea]
    have hb_edge : edge (machine newOps newRows) q k = expand newOps eb := by
      simp [edge, row, machine, translate, hb, heb]
    rw [ha_edge, hb_edge]
    refine ⟨by simpa [machine, expand] using hto_lt,
      by simp [expand, hto_eq], oldP, newP,
      by simp [expand, hold], by simp [expand, hnew], by simpa [expand] using hproj⟩

theorem check_projection_preserves
    {L T U : Type}
    {lReader : LayoutLookup L} {lEnv : L} {layouts : Nat → Layout}
    {oReader : Lookup T} {oPool : T} {oldOps : GraphModel.Pool}
    {nReader : Lookup U} {nPool : U} {newOps : GraphModel.Pool}
    {oldRows newRows : Slice moves.graph.Row}
    (hL : Layouts lReader lEnv layouts)
    (hOld : Programs oReader oPool oldOps)
    (hNew : Programs nReader nPool newOps)
    (pass : moves.graph.check_projection lReader oReader nReader
      oldRows newRows lEnv oPool nPool = .ok true)
    {p : Path.Bytes} (ok : Path.Canonical p) :
    TDFA.run (machine oldOps oldRows) p = TDFA.run (machine newOps newRows) p :=
  (check_projection_sound hL hOld hNew pass).preserves p (Path.canonical_of_success ok).2.2


open GateStudy.ControlProof
abbrev Finish := Nat × Option Nat × List Source
abbrev Pool := Usize → List Source

/-- Both graphs use the same program pool. The control comparison sees
    the register count, winner, ordered EOF operands and edge program IDs. -/
structure Shared {S : Type} (v : View S Finish) (rows : Slice S)
    (pool : Pool) (g : Machine) : Prop where
  finish : ∀ (q : Usize) a, rows.val[q.val]? = some a →
    v.output a = ((row g q.val).count, (row g q.val).winner, (row g q.val).values)
  cell : ∀ (q : Usize) a, rows.val[q.val]? = some a → ∀ k : Usize, k.val < 94 →
    let e := edge g q.val k.val
    let cmd := v.edge a k
    e.target = cmd.1.val ∧ e.moves = pool cmd.2

def execute (pool : Pool) (out : Finish) (bank : Bank) (pos : Nat) :
    List Usize → Output
  | [] => (out.2.1, out.2.2.map (read bank pos))
  | op :: ops => execute pool out (transfer ⟨0, pool op⟩ bank pos) (pos + 1) ops

variable {S T : Type} {v : View S Finish} {w : View T Finish}
  {src : Slice S} {dst : Slice T} {pool : Pool} {m : Slice Usize}

private theorem interpret (l : Shared v src pool g) (q : Usize) (bank : Bank) (pos : Nat)
    (p : Path.Bytes) (valid : p.all Path.graphic) (ops : List Usize) (out : Finish)
    (h : trace v src q (p.map (column 33)) = some (ops, out)) :
    runFrom g q.val bank pos p = execute pool out bank pos ops := by
  induction p generalizing q bank pos ops with
  | nil =>
    cases cell : src.val[q.val]? <;> simp [trace, cell] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [execute, runFrom, finish, l.finish q _ cell]
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    simp only [List.map_cons, trace] at h
    cases cell : src.val[q.val]? with
    | none => simp [cell] at h
    | some a =>
      have bound : (column 33 b).val < 94 := by
        have hb := valid.1
        simp [Path.graphic, UInt8.le_iff_toNat_le] at hb
        simp [column]; omega
      have step := l.cell q a cell _ bound
      cases dest : v.edge a (column 33 b) with
      | mk next op =>
        rw [dest] at step
        simp [column] at step
        simp only [cell, Option.bind_eq_bind, Option.bind, dest] at h
        cases rest : trace v src next (bs.map (column 33)) with
        | none => simp [rest] at h
        | some pair =>
          obtain ⟨tail, y⟩ := pair
          simp [rest] at h
          obtain ⟨rfl, rfl⟩ := h
          have update : transfer (edge g q.val (b.toNat - 33)) bank pos =
              transfer ⟨0, pool op⟩ bank pos := by
            funext i
            simp [transfer, move, step.2]
          rw [runFrom, execute, step.1, update]
          exact ih next _ _ valid.2 tail rest

theorem quotient (left : Shared v src pool g) (right : Shared w dst pool h)
    (pass : simulation.check (reader 94#usize v w) src dst m = .ok true)
    {p : Path.Bytes} (ok : Path.Canonical p) : TDFA.run g p = TDFA.run h p := by
  obtain ⟨_, ⟨ops, out⟩, a, b⟩ := canonical _ v w pass 33 (by decide) ok
  have graphic := (Path.canonical_of_success ok).2.2
  exact (interpret left 0#usize _ 0 p graphic ops out a).trans
    (interpret right 0#usize _ 0 p graphic ops out b).symm

/-- Concrete control-quotient view for production `moves::graph::Row`, matching
    `impl simulation::MachineRow for Row` in `tagged/control.rs`. -/
def rowView : View moves.graph.Row Finish where
  output r := (r.count.val, r.finish.winner.map UScalar.val,
    (alloc.vec.Vec.deref r.finish.values).val.map MovesProof.decode)
  edge r k := match r.edges.val[k.val]? with
    | some e => (e.to, e.op)
    | none => (0#usize, 0#usize)

theorem rowView_shared (ops : GraphModel.Pool) (rows : Slice moves.graph.Row) :
    Shared rowView rows (fun id => (ops id).map MovesProof.decode) (machine ops rows) where
  finish q a hq := by
    simp [rowView, row, machine, translate, hq]
  cell q a hq k hk := by
    have hlen : a.edges.val.length = 94 := by simp
    have ⟨e, he⟩ : ∃ e, a.edges.val[k.val]? = some e := by
      exact ⟨a.edges.val[k.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    simp [rowView, edge, row, machine, translate, hq, he, expand]

/-- Concrete soundness of `simulation::check` on production `moves::graph::Row`
    slices sharing a program pool (used by `tagged/control.rs`). -/
theorem row_quotient_preserves (ops : GraphModel.Pool)
    {oldRows newRows : Slice moves.graph.Row} {m : Slice Usize}
    (pass : simulation.check (reader 94#usize rowView rowView) oldRows newRows m = .ok true)
    {p : Path.Bytes} (ok : Path.Canonical p) :
    TDFA.run (machine ops oldRows) p = TDFA.run (machine ops newRows) p :=
  quotient (rowView_shared ops oldRows) (rowView_shared ops newRows) pass ok


/-- Compact, optionally share registers, optionally collapse control
    states. Any finite sequence of these checked steps is sound. -/
inductive Reduces : Machine → Machine → Prop where
  | same (g : Machine) : Reduces g g
  | registers {g h : Machine} (f : Project g h) : Reduces g h
  | control {g h : Machine} {S T : Type} {v : View S Finish} {w : View T Finish}
      {src : Slice S} {dst : Slice T} {pool : Pool} {m : Slice Usize}
      (left : Shared v src pool g) (right : Shared w dst pool h)
      (pass : simulation.check (reader 94#usize v w) src dst m = .ok true) : Reduces g h
  | trans {g h k : Machine} (first : Reduces g h) (second : Reduces h k) : Reduces g k

theorem Reduces.checked_projection
    {L T U : Type}
    {lReader : LayoutLookup L} {lEnv : L} {layouts : Nat → Layout}
    {oReader : Lookup T} {oPool : T} {oldOps : GraphModel.Pool}
    {nReader : Lookup U} {nPool : U} {newOps : GraphModel.Pool}
    {oldRows newRows : Slice moves.graph.Row}
    (hL : Layouts lReader lEnv layouts)
    (hOld : Programs oReader oPool oldOps)
    (hNew : Programs nReader nPool newOps)
    (pass : moves.graph.check_projection lReader oReader nReader
      oldRows newRows lEnv oPool nPool = .ok true) :
    Reduces (machine oldOps oldRows) (machine newOps newRows) :=
  .registers (check_projection_sound hL hOld hNew pass)

theorem Reduces.row_quotient (ops : GraphModel.Pool)
    {oldRows newRows : Slice moves.graph.Row} {m : Slice Usize}
    (pass : simulation.check (reader 94#usize rowView rowView) oldRows newRows m = .ok true) :
    Reduces (machine ops oldRows) (machine ops newRows) :=
  .control (rowView_shared ops oldRows) (rowView_shared ops newRows) pass

theorem Reduces.preserves (steps : Reduces g h) {p : Path.Bytes} (valid : Path.Canonical p) :
    TDFA.run g p = TDFA.run h p := by
  induction steps with
  | same => rfl
  | registers f => exact f.preserves p (Path.canonical_of_success valid).2.2
  | control l r pass => exact quotient l r pass valid
  | trans _ _ first second => exact first.trans second

/-- Concrete graph storage (rows + dereferenced op slices) paired with its
    decoded TDFA semantics for `Contract.Framework.CheckedPass`. -/
abbrev GraphSlice := Slice moves.graph.Row × Slice (Slice moves.Source)

def sliceOps (pool : Slice (Slice moves.Source)) : GraphModel.Pool := fun id =>
  (pool.val[id.val]?.map (fun op => op.val)).getD []

private def sliceLookup : Lookup (Slice (Slice moves.Source)) where
  FnMutInst := ⟨⟨fun p i => p.index_usize i⟩, fun p i => do
    let op ← p.index_usize i
    Result.ok (op, p)⟩
  call p i := p.index_usize i

private def sliceLayoutLookup : LayoutLookup (Slice Layout) where
  FnMutInst := ⟨⟨fun ls q => ls.index_usize q⟩, fun ls q => do
    let l ← ls.index_usize q
    Result.ok (l, ls)⟩
  call ls q := ls.index_usize q

def graphSemantics (n : Nat) : Contract.Framework.SelectorSemantics n GraphSlice where
  run g p := TDFA.decode n p.length (TDFA.run (machine (sliceOps g.2) g.1) p)

/-- Direct `Contract.Framework.CheckedPass` instance for the extracted
    whole-graph register-projection validator `moves::graph::check_projection`. -/
noncomputable def projectionPass (n : Nat)
    (propose : GraphSlice → Option (GraphSlice × Slice Layout)) :
    Contract.Framework.CheckedPass (graphSemantics n) where
  Cert := Slice Layout
  propose := propose
  check g g' ls :=
    match (moves.graph.check_projection sliceLayoutLookup sliceLookup sliceLookup g.1 g'.1 ls g.2 g'.2).match with
    | .ok true => true
    | _ => false
  sound g g' ls ok p canon := by
    have hpass : moves.graph.check_projection sliceLayoutLookup sliceLookup sliceLookup
        g.1 g'.1 ls g.2 g'.2 = .ok true := by
      cases h : (moves.graph.check_projection sliceLayoutLookup sliceLookup sliceLookup
          g.1 g'.1 ls g.2 g'.2).match with
      | ok b =>
        cases b
        · simp [h] at ok
        · exact Result.match.isOk.mp h
      | _ => simp [h] at ok
    have hL : Layouts sliceLayoutLookup ls (fun q => (ls.val[q]?).getD (Slice.from [] (by simp))) := by
      intro q l hq
      change ls.index_usize q = .ok l at hq
      simp [read_inv hq]
    have hOld : Programs sliceLookup g.2 (sliceOps g.2) := by
      intro id op h
      change g.2.index_usize id = .ok op at h
      simp [sliceOps, read_inv h]
    have hNew : Programs sliceLookup g'.2 (sliceOps g'.2) := by
      intro id op h
      change g'.2.index_usize id = .ok op at h
      simp [sliceOps, read_inv h]
    simp only [graphSemantics, check_projection_preserves hL hOld hNew hpass canon]

def rowSemantics (ops : GraphModel.Pool) (n : Nat) :
    Contract.Framework.SelectorSemantics n (Slice moves.graph.Row) where
  run rows p := TDFA.decode n p.length (TDFA.run (machine ops rows) p)

/-- Direct `Contract.Framework.CheckedPass` instance for the extracted
    `simulation::check` control-quotient validator on `moves::graph::Row`. -/
noncomputable def quotientPass (ops : GraphModel.Pool) (n : Nat)
    (propose : Slice moves.graph.Row → Option (Slice moves.graph.Row × Slice Usize)) :
    Contract.Framework.CheckedPass (rowSemantics ops n) where
  Cert := Slice Usize
  propose := propose
  check src dst m :=
    match (simulation.check (reader 94#usize rowView rowView) src dst m).match with
    | .ok true => true
    | _ => false
  sound src dst m ok p canon := by
    have hpass : simulation.check (reader 94#usize rowView rowView) src dst m = .ok true := by
      cases h : (simulation.check (reader 94#usize rowView rowView) src dst m).match with
      | ok b =>
        cases b
        · simp [h] at ok
        · exact Result.match.isOk.mp h
      | _ => simp [h] at ok
    simp only [rowSemantics, row_quotient_preserves ops hpass canon]

open Aeneas.Std.WP
variable {n : Nat} {rules : Routing.Rules n}

def lowered (h : Machine) (bound : MovesProof.Bounded h) (p : Path.Bytes) :=
  MovesProof.runFrom h (MovesProof.compile h bound) 0 (fun _ => 0) 0 p

theorem selection (build : TaggedProof.Build rules g) (steps : Reduces g h)
    (bound : MovesProof.Bounded h) {p : Path.Bytes} (valid : Path.Canonical p) :
    spec (lowered h bound p) fun out =>
      decode n p.length out = some (Routing.select rules p) := by
  apply spec_mono (MovesProof.every_path h bound 0 (fun _ => 0) 0 p)
  intro out eq
  change out = TDFA.run h p at eq
  rw [eq, ← steps.preserves valid]
  exact build.select valid

open GateStudy.Contract GateStudy.Spec.IAP
variable {α Config Program : Type} {project : Config → Input α}
  {env : EmitterProof.Environment Config Program} {config : Config} {files : Files} {program : Program}

/-- The emitted policy file and the sparse register assignments are
    connected here. Rendering selectors.rs remains a separate obligation. -/
theorem request (accepted : RustAccepted project (EmitterProof.build project env) config files program)
    {read : ReadPattern} (ok : PatternsDefined read (project config))
    (j : HostId (project config))
    (build : TaggedProof.Build (meaning accepted.nix ok j).rules g)
    (steps : Reduces g h) (bound : MovesProof.Bounded h)
    (ctx : Context (routeCount (project config) j) (project config).policies.length)
    {p : Path.Bytes} (raw : Path.Bytes) (path : Path.canon raw = some p) :
    files.policies = Predicate.file (Predicate.code accepted.nix) ∧
    let site := meaning accepted.nix ok j
    let native : NativeDecision (project config).policies.length :=
      fun k => authorizeWith (fun _ s =>
        (Predicate.run k.val (provider accepted.nix k) s.slots
          (Predicate.code accepted.nix)).getD false)
    spec (lowered h bound p) fun out =>
      (decode (routeCount (project config) j) p.length out).map (dispatch site ctx native) =
        some (decidePath site ctx raw) := by
  obtain ⟨file, decision⟩ := EmitterProof.request accepted ok j ctx raw p path
  refine ⟨file, ?_⟩
  apply spec_mono (selection build steps bound (Path.canonical_of_success path).1)
  intro out eq
  rw [eq]
  exact congrArg some decision

#print axioms Project.preserves
#print axioms check_projection_sound
#print axioms check_projection_preserves
#print axioms quotient
#print axioms row_quotient_preserves
#print axioms projectionPass
#print axioms quotientPass
#print axioms Reduces.preserves
#print axioms selection
#print axioms request
end GateStudy.ReductionProof
