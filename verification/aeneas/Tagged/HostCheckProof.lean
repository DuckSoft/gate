import Frontend.DriverCheckProof
import Tagged.LiveTrackProof
import Tagged.GraphModel
import Tagged.HandoffProof
import Tagged.PackedRows
import Tagged.NativeProof
import Tagged.ArmsProof

/-!
# Host Driver Translation Validation Proofs (Tagged Layer)

Soundness proofs for the compile-time pure slice validators in
`gate-codegen/src/{tagged/live, tagged/moves/graph, tagged/emit/table/cells, selectors/ranges}.rs`
(Step 6c), directly discharging the remaining host driver premises in Layer 3:

1. `live::check_live` → tagged liveness (`checked_live_at_finish`,
   `checked_live_before_step`, `checked_live_cursor` / `LiveOrderProof.Aligned`),
   bypassing `sort_unstable`, `dedup`, predecessor graphs, and reverse worklists.
2. `moves::graph::is_terminal` → `IdentityProof.Terminal`.
3. `moves::graph::max_count` → exact register bank maximum
   (`(g.toList.map TDFA.Row.count).max? = some m`, directly matching
   `SelectorText.Maximum`) and `∀ r ∈ g, r.count ≤ m`.
4. `moves::graph::check_partition` → constructs `HandoffProof.Layout` and
   proves table-region closure (`table l = true → table (next l k) = true`),
   bypassing `plan.rs::Trie` / `BTreeMap` / `BTreeSet`.
5. `cells::check_row` & `cells::check_addresses` → panic-free readback and
   packed table address invariants discharging `PackedRows.Rows` and
   `PackedRows.Checked` (replacing `assert!` and `std::ptr::eq`).
6. `selectors::ranges::check_groups` → proves every native arm has non-empty,
   strictly ascending, bounded keys and `NativeProof.choose` decodes every byte
   `first + k` to the exact expected action (bypassing `BTreeMap` grouping).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP GateStudy.Loops GateStudy.Spec
open GateStudy.ControlProof GateStudy.DriverCheckProof GateStudy.GraphModel
open GateStudy.HandoffProof GateStudy.PackedProof GateStudy.NativeProof
open GateStudy.LiveProof GateStudy.LiveOrderProof GateStudy.LiveTrackProof

namespace GateStudy.HostCheckProof

/-! ## 1. Tagged Liveness & Seek Alignment from `live::check_live` -/

private theorem ordered_self {α : Type} [BEq α] [LawfulBEq α] (src : List α) (nd : src.Nodup) :
    Ordered src src := by
  induction src with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have skip : ∀ x ∈ xs, (a :: xs).idxOf x = xs.idxOf x + 1 := by
      intro x hx
      have neq : a ≠ x := fun eq => fresh (eq.symm ▸ hx)
      simp [neq]
    constructor
    · intro x hx; rw [skip x hx]; simp
    · exact (ih rest).imp_of_mem fun {x y} hx hy lt => by
        rw [skip x hx, skip y hy]; omega

theorem aligned_of_sublist (source : Slice Usize) (dst : List Usize)
    (nd : source.val.Nodup) (sub : dst.Sublist source.val) :
    Aligned source 0#usize dst := by
  have increasing : Ordered source.val dst := (ordered_self _ nd).sublist sub
  suffices go : ∀ xs, xs ⊆ source.val → Ordered source.val xs →
      ∀ cursor : Usize, (∀ k ∈ xs, cursor.val ≤ source.val.idxOf k) →
        Aligned source cursor xs from
    go dst sub.subset increasing 0#usize (by simp)
  intro xs
  induction xs with
  | nil => intros; trivial
  | cons k ks ih =>
    intro inside sorted cursor below
    have mem := inside List.mem_cons_self
    rw [Aligned]
    apply spec_mono (LiveOrderProof.seek source k cursor nd mem (below k List.mem_cons_self))
    intro j at_j
    refine ⟨at_j, by rw [at_j]; exact List.getElem?_idxOf mem, ?_⟩
    obtain ⟨gt, rest⟩ := List.pairwise_cons.mp sorted
    apply ih (fun _ h => inside (List.mem_cons_of_mem _ h)) rest
    intro x hx
    rw [at_j]
    exact (gt x hx).le

section CheckedLive

variable {S T : Type} {v : View S (Option U32)} {w : View T (Option U32)}
  {src : Slice S} {dst : Slice T} {m : Slice Usize} {g : TDFA.Machine}
  {sets : Slice (alloc.vec.Vec Usize)} {planCount : Nat}
  {winOf : Usize → Option U32} {usesOf : Usize → Bool} {stepOf : Usize → Usize → Usize}

private theorem proj_lookup (p : LiveTrackProof.Projection v w src dst m g)
    {q : Nat} (bound : q < g.size) :
    ∃ j b, m.val[q]? = some j ∧ dst.val[j.val]? = some b ∧
      (TDFA.row g q).winner = (w.output b).map UScalar.val ∧
      ∀ k : Usize, k < 94#usize →
        m.val[(TDFA.edge g q k.val).target]? = some ((DfaProof.graphicView w).edge b k).1 := by
  rw [p.size] at bound
  let i := Usize.ofNatCore q (by
    have h := src.property
    simp [Usize.max, Usize.numBits, UScalarTy.numBits] at h ⊢; omega)
  have eq : i.val = q := rfl
  have sim := check_sound _ _ _ p.check
  obtain ⟨a, b, j, ha, hm, hb, out, edges⟩ := sim.rows i (by rwa [eq])
  rw [← eq]
  refine ⟨j, b, hm, hb, (p.graph.winner i a ha).trans (congrArg (Option.map UScalar.val) out), ?_⟩
  intro k hk
  rw [p.graph.step i a ha k (by scalar_tac)]
  exact (edges k hk).2

theorem checked_live_at_finish
    (p : LiveTrackProof.Projection v w src dst m g)
    (inv : LiveInvariant sets planCount winOf usesOf stepOf)
    (hlen : sets.val.length = dst.val.length)
    (hwin : ∀ (j : Usize) b, dst.val[j.val]? = some b → winOf j = w.output b)
    (id : Usize) (huse : usesOf id = true)
    (q : Nat) (winner : (TDFA.row g q).winner = some id.val) :
    Present sets m id q := by
  have inside : q < g.size := by
    by_contra no
    have none : g[q]? = none := Array.getElem?_eq_none (by omega)
    unfold TDFA.row at winner
    rw [none] at winner
    contradiction
  obtain ⟨base, b, atBase, read, h, _⟩ := proj_lookup p inside
  have hlt : base.val < sets.val.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨wid, hwid_eq, hwid_val⟩ : ∃ wid : U32, w.output b = some wid ∧ wid.val = id.val := by
    rw [h] at winner
    cases ho : w.output b with
    | none => simp [ho] at winner
    | some wid => simp [ho] at winner; exact ⟨wid, rfl, winner⟩
  have hcast_eq : UScalar.cast .Usize wid = id := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
    · exact hwid_val
    · simp [UScalarTy.numBits]
  have hvq : sets.val[base.val]? = some sets.val[base.val] := List.getElem?_eq_getElem hlt
  have hseed := inv.seed base sets.val[base.val] wid hvq ((hwin base b read).trans hwid_eq)
  rw [hcast_eq] at hseed
  refine ⟨base, atBase, ?_⟩
  simp [contents, hvq]
  exact hseed.2 huse

theorem checked_live_before_step
    (p : LiveTrackProof.Projection v w src dst m g)
    (inv : LiveInvariant sets planCount winOf usesOf stepOf)
    (hlen : sets.val.length = dst.val.length)
    (hstep : ∀ (j : Usize) b, dst.val[j.val]? = some b → ∀ k : Usize, k.val < 94 →
      stepOf j k = ((DfaProof.graphicView w).edge b k).1)
    (id : Usize) (q : Nat) (b : UInt8) (hb : Path.graphic b)
    (next : Present sets m id (TDFA.edge g q (b.toNat - 33)).target) :
    Present sets m id q := by
  by_cases inside : q < g.size
  · obtain ⟨base, a, atBase, read, _, edges⟩ := proj_lookup p inside
    have bound : column 33 b < 94#usize := by
      simp [Path.graphic, UInt8.le_iff_toNat_le] at hb
      simp [column]; omega
    obtain ⟨target, atNext, mem⟩ := next
    have edgeEq := edges (column 33 b) bound
    have hcolv : (column 33 b).val = b.toNat - 33 := by simp [column]
    rw [hcolv] at edgeEq
    have eq := Option.some.inj (atNext.symm.trans edgeEq)
    have hlt : base.val < sets.val.length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp read).1
    have hvq : sets.val[base.val]? = some sets.val[base.val] := List.getElem?_eq_getElem hlt
    have hback := inv.back base sets.val[base.val] (column 33 b) hvq (by scalar_tac)
    rw [hstep base a read (column 33 b) (by scalar_tac), ← eq] at hback
    have htlt : target.val < sets.val.length := hback.1
    have hvt : sets.val[target.val]? = some sets.val[target.val] := List.getElem?_eq_getElem htlt
    have hmem' : id ∈ sets.val[target.val].val := by simpa [contents, hvt] using mem
    refine ⟨base, atBase, ?_⟩
    simp [contents, hvq]
    exact (hback.2 sets.val[target.val] hvt).subset hmem'
  · have none : g[q]? = none := Array.getElem?_eq_none (by omega)
    unfold TDFA.edge TDFA.row at next
    rw [none] at next
    exact next

theorem checked_live_cursor
    (p : LiveTrackProof.Projection v w src dst m g)
    (inv : LiveInvariant sets planCount winOf usesOf stepOf)
    (hlen : sets.val.length = dst.val.length)
    (hstep : ∀ (j : Usize) b, dst.val[j.val]? = some b → ∀ k : Usize, k.val < 94 →
      stepOf j k = ((DfaProof.graphicView w).edge b k).1)
    (q : Nat) (bound : q < g.size) (b : UInt8) (hb : Path.graphic b)
    (base target : Usize) (here : m.val[q]? = some base)
    (there : m.val[(TDFA.edge g q (b.toNat - 33)).target]? = some target)
    (source : Slice Usize) (actual : source.val = contents sets base) :
    Aligned source 0#usize (contents sets target) := by
  obtain ⟨i, a, hi, read, _, edges⟩ := proj_lookup p bound
  have hbase := Option.some.inj (hi.symm.trans here)
  subst base
  have small : column 33 b < 94#usize := by
    simp [Path.graphic, UInt8.le_iff_toNat_le] at hb
    simp [column]; omega
  have step := edges (column 33 b) small
  have hcolv : (column 33 b).val = b.toNat - 33 := by simp [column]
  rw [hcolv] at step
  have eq := Option.some.inj (there.symm.trans step)
  have hlt : i.val < sets.val.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp read).1
  have hvq : sets.val[i.val]? = some sets.val[i.val] := List.getElem?_eq_getElem hlt
  have hback := inv.back i sets.val[i.val] (column 33 b) hvq (by scalar_tac)
  rw [hstep i a read (column 33 b) (by scalar_tac), ← eq] at hback
  have htlt : target.val < sets.val.length := hback.1
  have hvt : sets.val[target.val]? = some sets.val[target.val] := List.getElem?_eq_getElem htlt
  have hsub : (contents sets target).Sublist source.val := by
    rw [actual]; simp [contents, hvq, hvt]
    exact hback.2 sets.val[target.val] hvt
  have hnd : source.val.Nodup := by
    have hasc := (inv.ascending i.val sets.val[i.val] hvq).1
    have : source.val = sets.val[i.val].val := by rw [actual]; simp [contents, hvq]
    rw [this]
    have hs : (alloc.vec.Vec.deref sets.val[i.val]).val = sets.val[i.val].val := by
      simp [alloc.vec.Vec.deref]
    rw [← hs]
    exact strictly_ascending_nodup hasc
  exact aligned_of_sublist source (contents sets target) hnd hsub

end CheckedLive

/-! ## 2. Terminal Identity Self-Loop Check (`moves::graph::is_terminal`) -/

private theorem eq_of_not_bne {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : ¬((a != b) = true)) : a = b := by
  simpa [bne_iff_ne] using h

private theorem lt_val_of_lt {a b : Usize} (h : a < b) : a.val < b.val := by scalar_tac
private theorem le_val_of_not_lt {a b : Usize} (h : ¬(a < b)) : b.val ≤ a.val := by scalar_tac
private theorem lt_val_of_not_ge {a b : Usize} (h : ¬(a ≥ b)) : a.val < b.val := by scalar_tac

private theorem array_index_inv {T : Type} {n : Usize} {a : Aeneas.Std.Array T n}
    {k : Usize} {x : T} (h : Aeneas.Std.Array.index_usize a k = .ok x) :
    a.val[k.val]? = some x := by
  unfold Aeneas.Std.Array.index_usize at h
  cases hget : a.val[k.val]? with
  | none => simp [hget] at h
  | some y => simp [hget] at h; rw [h]

private theorem is_terminal_edges_loop_sound {T : Type} {reader : Lookup T} {pool : T}
    {ops : Pool} (hOps : Programs reader pool ops)
    (r : moves.graph.Row) (q k : Usize)
    (h : moves.graph.is_terminal_edges_loop reader r q pool k = .ok true) :
    ∀ c, c < 94 → k.val ≤ c →
      ∃ e : moves.graph.Edge, r.edges.val[c]? = some e ∧ e.to = q ∧
        ∃ op : Slice moves.Source, ops e.op = op.val ∧ moves.identity op = .ok true := by
  have hdec : ∀ d (k : Usize), 94 - k.val = d →
      moves.graph.is_terminal_edges_loop reader r q pool k = .ok true →
      ∀ c, c < 94 → k.val ≤ c →
        ∃ e : moves.graph.Edge, r.edges.val[c]? = some e ∧ e.to = q ∧
          ∃ op : Slice moves.Source, ops e.op = op.val ∧ moves.identity op = .ok true := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k hd hrun c hc hkc
      rw [moves.graph.is_terminal_edges_loop.eq_def] at hrun
      simp only [GraphModel.width_ok, bind_ok] at hrun
      have hklt : k < 94#usize := by scalar_tac
      simp only [hklt, ↓reduceIte] at hrun
      obtain ⟨e, he, hrun⟩ := bind_inv hrun
      split at hrun
      · simp at hrun
      rename_i hto
      obtain ⟨op, hop, hrun⟩ := bind_inv hrun
      obtain ⟨bid, hbid, hrun⟩ := bind_inv hrun
      cases bid with
      | false => simp at hrun
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨k1, hk1, hrun⟩ := bind_inv hrun
        by_cases heq : c = k.val
        · subst heq
          exact ⟨e, array_index_inv he, eq_of_not_bne hto, op, hOps e.op op hop, hbid⟩
        · exact ih (94 - k1.val) (by have := next_inv hk1; omega) k1 rfl hrun c hc
            (by have := next_inv hk1; omega)
  exact hdec (94 - k.val) k rfl h

theorem is_terminal_sound {T : Type} {reader : Lookup T} {pool : T} {ops : Pool}
    (hOps : Programs reader pool ops)
    {rows : Slice moves.graph.Row} {q : Usize} {r : moves.graph.Row}
    (hget : rows.val[q.val]? = some r)
    (check : moves.graph.is_terminal reader r q pool = .ok true) :
    IdentityProof.Terminal (machine ops rows) q.val := by
  have hall := is_terminal_edges_loop_sound hOps r q 0#usize check
  intro k hk
  obtain ⟨e, heget, hto, op, hop, hid⟩ := hall k hk (by simp)
  have hedge : TDFA.edge (machine ops rows) q.val k =
      { target := e.to.val, moves := (ops e.op).map MovesProof.decode } := by
    simp [TDFA.edge, TDFA.row, machine, translate, expand, hget, heget]
  refine ⟨?_, op, ?_, hid⟩
  · rw [hedge, hto]
  · rw [hedge, hop]

/-! ## 3. Register Bank Maximum (`moves::graph::max_count`) -/

private theorem max_count_loop_sound (rows : Slice moves.graph.Row) (acc i out : Usize)
    (h : moves.graph.max_count_loop rows acc i = .ok out) :
    acc.val ≤ out.val ∧
    (∀ k r, i.val ≤ k → rows.val[k]? = some r → r.count.val ≤ out.val) ∧
    (out.val = acc.val ∨ ∃ k r, i.val ≤ k ∧ rows.val[k]? = some r ∧ r.count.val = out.val) := by
  have hdec : ∀ d (acc i : Usize), rows.val.length - i.val = d →
      moves.graph.max_count_loop rows acc i = .ok out →
      acc.val ≤ out.val ∧
      (∀ k r, i.val ≤ k → rows.val[k]? = some r → r.count.val ≤ out.val) ∧
      (out.val = acc.val ∨ ∃ k r, i.val ≤ k ∧ rows.val[k]? = some r ∧ r.count.val = out.val) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro acc i hd hrun
      rw [moves.graph.max_count_loop.eq_def] at hrun
      dsimp only at hrun
      split at hrun
      · rename_i hlt
        obtain ⟨r, hr, hrun⟩ := bind_inv hrun
        have hri : rows.val[i.val]? = some r := read_inv hr
        obtain ⟨acc1, hacc1, hrun⟩ := bind_inv hrun
        obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
        have hacc1_spec : acc1.val = max acc.val r.count.val := by
          split at hacc1 <;> simp at hacc1 <;> subst hacc1 <;> scalar_tac
        have hrec := ih (rows.val.length - i2.val) (by have := next_inv hi2; scalar_tac) acc1 i2 rfl hrun
        refine ⟨by omega, ?_, ?_⟩
        · intro k rk hge hrk
          by_cases hki : k = i.val
          · subst hki
            have hreq : rk = r := Option.some.inj (hrk.symm.trans hri)
            subst hreq; omega
          · exact hrec.2.1 k rk (by have := next_inv hi2; omega) hrk
        · rcases hrec.2.2 with heq | ⟨k, rk, hge, hrk, hkeq⟩
          · by_cases hgt : acc.val < r.count.val
            · exact .inr ⟨i.val, r, le_refl _, hri, by
                rw [heq, hacc1_spec]; exact (Nat.max_eq_right (Nat.le_of_lt hgt)).symm⟩
            · exact .inl (by
                rw [heq, hacc1_spec]; exact Nat.max_eq_left (Nat.le_of_not_lt hgt))
          · exact .inr ⟨k, rk, by have := next_inv hi2; omega, hrk, hkeq⟩
      · simp at hrun
        subst hrun
        refine ⟨le_refl _, fun k rk hge hrk => ?_, .inl rfl⟩
        have hlt := (List.getElem?_eq_some_iff.mp hrk).1
        scalar_tac
  exact hdec (rows.val.length - i.val) acc i rfl h

theorem max_count_sound (ops : Pool) {rows : Slice moves.graph.Row} {m : Usize}
    (check : moves.graph.max_count rows = .ok (some m)) :
    ((machine ops rows).toList.map TDFA.Row.count).max? = some m.val ∧
    ∀ r ∈ (machine ops rows).toList, r.count ≤ m.val := by
  unfold moves.graph.max_count at check
  obtain ⟨empty, hempty, check⟩ := bind_inv check
  cases empty with
  | true => simp at check
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at check
    obtain ⟨r0, hr0, check⟩ := bind_inv check
    obtain ⟨out, hout, ret⟩ := bind_inv check
    simp at ret
    subst ret
    have hfacts := max_count_loop_sound rows r0.count 1#usize out hout
    have hle_all : ∀ r ∈ (machine ops rows).toList, r.count ≤ out.val := by
      intro r hr
      simp only [machine, List.toList_toArray, List.mem_map] at hr
      obtain ⟨raw, hraw, rfl⟩ := hr
      obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp hraw
      cases k with
      | zero =>
        have hreq : raw = r0 := Option.some.inj (hget.symm.trans (read_inv hr0))
        subst hreq
        simpa [translate] using hfacts.1
      | succ k =>
        simpa [translate] using hfacts.2.1 (k + 1) raw (by simp) hget
    have hmem_max : out.val ∈ (machine ops rows).toList.map TDFA.Row.count := by
      simp only [machine, List.toList_toArray, List.map_map, List.mem_map]
      rcases hfacts.2.2 with heq | ⟨k, rk, _, hget, hkeq⟩
      · exact ⟨r0, List.mem_of_getElem? (read_inv hr0), by simp [translate, heq]⟩
      · exact ⟨rk, List.mem_of_getElem? hget, by simp [translate, hkeq]⟩
    refine ⟨?_, hle_all⟩
    rw [List.max?_eq_some_iff]
    refine ⟨hmem_max, fun x hx => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact hle_all r hr

/-! ## 4. Tagged Prefix Partition & Table Closure (`moves::graph::check_partition`) -/

private theorem check_partition_edges_loop_sound {T0 T1 T2 : Type}
    {fBase : core.ops.function.Fn T0 Usize Usize}
    {fTable : core.ops.function.Fn T1 Usize Bool}
    {fNext : core.ops.function.Fn T2 (Usize × Usize) Usize}
    {cBase : T0} {cTable : T1} {cNext : T2}
    {baseOf : Usize → Usize} {tableOf : Usize → Bool} {nextOf : Usize → Usize → Usize}
    (hBase : ∀ i b, fBase.call cBase i = .ok b → b = baseOf i)
    (hTable : ∀ i t, fTable.call cTable i = .ok t → t = tableOf i)
    (hNext : ∀ i k d, fNext.call cNext (i, k) = .ok d → d = nextOf i k)
    (locCount locIdx : Usize) (locTable : Bool) (row : moves.graph.Row) (k : Usize)
    (h : moves.graph.check_partition_edges_loop fBase fTable fNext locCount locIdx locTable
      cBase cTable cNext row k = .ok true) :
    ∀ (c : Usize), k.val ≤ c.val → c.val < 94 →
      let dst := nextOf locIdx c
      dst.val < locCount.val ∧
      (∃ e : moves.graph.Edge, row.edges.val[c.val]? = some e ∧ baseOf dst = e.to) ∧
      (locTable = true → tableOf dst = true) := by
  have hdec : ∀ d (k : Usize), 94 - k.val = d →
      moves.graph.check_partition_edges_loop fBase fTable fNext locCount locIdx locTable
        cBase cTable cNext row k = .ok true →
      ∀ (c : Usize), k.val ≤ c.val → c.val < 94 →
        let dst := nextOf locIdx c
        dst.val < locCount.val ∧
        (∃ e : moves.graph.Edge, row.edges.val[c.val]? = some e ∧ baseOf dst = e.to) ∧
        (locTable = true → tableOf dst = true) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k hd hrun c hkc hc
      rw [moves.graph.check_partition_edges_loop.eq_def] at hrun
      simp only [GraphModel.width_ok, bind_ok] at hrun
      have hklt : k < 94#usize := by scalar_tac
      simp only [hklt, ↓reduceIte] at hrun
      obtain ⟨dst, hdst, hrun⟩ := bind_inv hrun
      have hdeq := hNext locIdx k dst hdst
      split at hrun
      · simp at hrun
      rename_i hdst_lt
      obtain ⟨bdst, hbdst, hrun⟩ := bind_inv hrun
      have hbdst_eq := hBase dst bdst hbdst
      obtain ⟨e, he, hrun⟩ := bind_inv hrun
      split at hrun
      · simp at hrun
      rename_i hto
      have heget : row.edges.val[k.val]? = some e := array_index_inv he
      have step : (locTable = true → tableOf dst = true) ∧
          ∃ k1 : Usize, k1.val = k.val + 1 ∧
            moves.graph.check_partition_edges_loop fBase fTable fNext locCount locIdx locTable
              cBase cTable cNext row k1 = .ok true := by
        cases locTable with
        | true =>
          simp only [↓reduceIte] at hrun
          obtain ⟨bt, hbt, hrun⟩ := bind_inv hrun
          cases bt with
          | false => simp at hrun
          | true =>
            simp only [↓reduceIte] at hrun
            obtain ⟨k1, hk1, hrun⟩ := bind_inv hrun
            exact ⟨fun _ => (hTable dst true hbt).symm, k1, next_inv hk1, hrun⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨k1, hk1, hrun⟩ := bind_inv hrun
          exact ⟨(fun h => by cases h), k1, next_inv hk1, hrun⟩
      obtain ⟨hclose, k1, hk1v, hrun1⟩ := step
      by_cases heq : c = k
      · subst heq
        subst hdeq
        refine ⟨by scalar_tac, ⟨e, heget, ?_⟩, hclose⟩
        rw [← hbdst_eq]
        exact eq_of_not_bne hto
      · have hne : c.val ≠ k.val := fun hv => heq (UScalar.eq_of_val_eq hv)
        exact ih (94 - k1.val) (by omega) k1 rfl hrun1 c (by omega) hc
  exact hdec (94 - k.val) k rfl h

private theorem check_partition_locs_loop_sound {T0 T1 T2 : Type}
    {fBase : core.ops.function.Fn T0 Usize Usize}
    {fTable : core.ops.function.Fn T1 Usize Bool}
    {fNext : core.ops.function.Fn T2 (Usize × Usize) Usize}
    {cBase : T0} {cTable : T1} {cNext : T2}
    {baseOf : Usize → Usize} {tableOf : Usize → Bool} {nextOf : Usize → Usize → Usize}
    (hBase : ∀ i b, fBase.call cBase i = .ok b → b = baseOf i)
    (hTable : ∀ i t, fTable.call cTable i = .ok t → t = tableOf i)
    (hNext : ∀ i k d, fNext.call cNext (i, k) = .ok d → d = nextOf i k)
    (rows : Slice moves.graph.Row) (locCount i : Usize)
    (h : moves.graph.check_partition_locs_loop fBase fTable fNext rows locCount
      cBase cTable cNext i = .ok true) :
    ∀ (l : Usize), i.val ≤ l.val → l.val < locCount.val →
      (baseOf l).val < rows.val.length ∧
      ∀ row, rows.val[(baseOf l).val]? = some row →
        ∀ (k : Usize), k.val < 94 →
          let dst := nextOf l k
          dst.val < locCount.val ∧
          (∃ e : moves.graph.Edge, row.edges.val[k.val]? = some e ∧ baseOf dst = e.to) ∧
          (tableOf l = true → tableOf dst = true) := by
  have hdec : ∀ d (i : Usize), locCount.val - i.val = d →
      moves.graph.check_partition_locs_loop fBase fTable fNext rows locCount
        cBase cTable cNext i = .ok true →
      ∀ (l : Usize), i.val ≤ l.val → l.val < locCount.val →
        (baseOf l).val < rows.val.length ∧
        ∀ row, rows.val[(baseOf l).val]? = some row →
          ∀ (k : Usize), k.val < 94 →
            let dst := nextOf l k
            dst.val < locCount.val ∧
            (∃ e : moves.graph.Edge, row.edges.val[k.val]? = some e ∧ baseOf dst = e.to) ∧
            (tableOf l = true → tableOf dst = true) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hd hrun l hli hl
      rw [moves.graph.check_partition_locs_loop.eq_def] at hrun
      have hilt : i < locCount := by scalar_tac
      simp only [ite_eq_left hilt] at hrun
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      have hbeq := hBase i b hb
      split at hrun
      · simp at hrun
      rename_i hb_lt
      obtain ⟨t, ht, hrun⟩ := bind_inv hrun
      have hteq := hTable i t ht
      obtain ⟨bed, hbed, hrun⟩ := bind_inv hrun
      cases bed with
      | false => simp at hrun
      | true =>
        simp only [ite_true] at hrun
        obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
        by_cases heq : l = i
        · subst heq
          subst hbeq hteq
          unfold moves.graph.check_partition_edges at hbed
          obtain ⟨row0, hrow0, hbed⟩ := bind_inv hbed
          refine ⟨by scalar_tac, fun row hrow k hk => ?_⟩
          have hreq : row = row0 := Option.some.inj (hrow.symm.trans (read_inv hrow0))
          subst hreq
          exact check_partition_edges_loop_sound hBase hTable hNext locCount l (tableOf l)
            row 0#usize hbed k (by simp) hk
        · have hne : l.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
          exact ih (locCount.val - i2.val) (by have := next_inv hi2; omega) i2 rfl hrun l
            (by have := next_inv hi2; omega) hl
  exact hdec (locCount.val - i.val) i rfl h

/-- Discharges `plan.rs::partition` (`Trie`, `BTreeMap`, `BTreeSet`) for tagged
    selectors: derives `HandoffProof.Layout` AND table-region closure directly
    from a passing `moves::graph::check_partition` call. -/
theorem check_partition_layout {T0 T1 T2 : Type}
    {fBase : core.ops.function.Fn T0 Usize Usize}
    {fTable : core.ops.function.Fn T1 Usize Bool}
    {fNext : core.ops.function.Fn T2 (Usize × Usize) Usize}
    {cBase : T0} {cTable : T1} {cNext : T2}
    {baseOf : Usize → Usize} {tableOf : Usize → Bool} {nextOf : Usize → Usize → Usize}
    (hBase : ∀ i b, fBase.call cBase i = .ok b → b = baseOf i)
    (hTable : ∀ i t, fTable.call cTable i = .ok t → t = tableOf i)
    (hNext : ∀ i k d, fNext.call cNext (i, k) = .ok d → d = nextOf i k)
    {rows : Slice moves.graph.Row} {locCount : Usize} {ops : Pool}
    (check : moves.graph.check_partition fBase fTable fNext rows locCount
      cBase cTable cNext = .ok true)
    (code : HandoffProof.Code Usize)
    (hEntry : code.entry = 0#usize)
    (hNextCode : ∀ (l : Usize) (k : Usize), l.val < locCount.val → k.val < 94 →
      code.next l k.val = nextOf l k)
    (hCmd : ∀ (l : Usize) (k : Nat), l.val < locCount.val → k < 94 →
      HandoffProof.Compiled (TDFA.edge (machine ops rows) (baseOf l).val k) (code.command l k)) :
    0 < locCount.val ∧
    (baseOf code.entry).val = 0 ∧
    (∀ l : Usize, l.val < locCount.val →
      (baseOf l).val < rows.val.length ∧
      ∀ k : Usize, k.val < 94 →
        (code.next l k.val).val < locCount.val ∧
        (baseOf (code.next l k.val)).val = (TDFA.edge (machine ops rows) (baseOf l).val k.val).target ∧
        HandoffProof.Compiled (TDFA.edge (machine ops rows) (baseOf l).val k.val) (code.command l k.val) ∧
        (tableOf l = true → tableOf (code.next l k.val) = true)) := by
  unfold moves.graph.check_partition at check
  obtain ⟨empty, _, check⟩ := bind_inv check
  cases empty with
  | true => simp at check
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at check
    split at check
    · simp at check
    rename_i hloc_ne
    have hloc_pos : 0 < locCount.val := by
      by_contra h0
      have : locCount = 0#usize := UScalar.eq_of_val_eq (by change locCount.val = 0; omega)
      exact hloc_ne this
    obtain ⟨b0, hb0, check⟩ := bind_inv check
    split at check
    · simp at check
    rename_i hb0_zero
    have hroot : (baseOf 0#usize).val = 0 := by
      have h1 := hBase 0#usize b0 hb0
      have h2 : b0 = 0#usize := eq_of_not_bne hb0_zero
      rw [← h1, h2]; rfl
    have hall := check_partition_locs_loop_sound hBase hTable hNext rows locCount 0#usize check
    refine ⟨hloc_pos, by rw [hEntry]; exact hroot, fun l hl => ?_⟩
    obtain ⟨hblt, hedges⟩ := hall l (by simp) hl
    refine ⟨hblt, fun k hk => ?_⟩
    have hget : rows.val[(baseOf l).val]? = some rows.val[(baseOf l).val] :=
      List.getElem?_eq_getElem hblt
    obtain ⟨hdst_lt, ⟨e, heget, hto⟩, hclose⟩ := hedges _ hget k hk
    rw [hNextCode l k hl hk]
    refine ⟨hdst_lt, ?_, hCmd l k.val hl hk, hclose⟩
    simp [TDFA.edge, TDFA.row, machine, translate, expand, hget, heget]
    exact congrArg UScalar.val hto

/-! ## 5. Panic-Free Packed Table Readback & Address Layout (`cells.rs`) -/

private theorem check_row_loop_sound {R E : Type}
    (reader : Readback.Lookup R) (edge : Readback.Lookup E)
    (base width : Usize) (classes : Slice U8) (read : R) (expected : E) (b : Usize)
    (run : cells.check_row_loop_loop reader edge base width classes read expected b = .ok true) :
    ∀ j (hj : j < classes.val.length), b.val ≤ j →
      ∃ idx cell dest op : Usize, idx.val = j ∧
        classes.val[j].val < width.val ∧ cell.val = base.val + classes.val[j].val ∧
        reader.call read cell = .ok (dest, op) ∧ edge.call expected idx = .ok (dest, op) := by
  have hdec : ∀ d (b : Usize), classes.val.length - b.val = d →
      cells.check_row_loop_loop reader edge base width classes read expected b = .ok true →
      ∀ j (hj : j < classes.val.length), b.val ≤ j →
        ∃ idx cell dest op : Usize, idx.val = j ∧
          classes.val[j].val < width.val ∧ cell.val = base.val + classes.val[j].val ∧
          reader.call read cell = .ok (dest, op) ∧ edge.call expected idx = .ok (dest, op) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro b hd hrun j hj hbj
      rw [cells.check_row_loop_loop.eq_def] at hrun
      dsimp only at hrun
      have hblt : b < classes.len := by simp [Slice.len]; omega
      simp only [hblt, ↓reduceIte] at hrun
      obtain ⟨c8, hc8, hrun⟩ := bind_inv hrun
      obtain ⟨col, hcol, hrun⟩ := bind_inv hrun
      simp only [lift, Result.ok.injEq] at hcol
      subst hcol
      split at hrun
      · simp at hrun
      rename_i hcol_lt
      obtain ⟨lim, _, hrun⟩ := bind_inv hrun
      split at hrun
      · simp at hrun
      obtain ⟨cell, hcell, hrun⟩ := bind_inv hrun
      obtain ⟨⟨dst, op⟩, hread, hrun⟩ := bind_inv hrun
      change (do let (target, command) ← edge.call expected b; _) = _ at hrun
      obtain ⟨⟨tgt, cmd⟩, hexp, hrun⟩ := bind_inv hrun
      change (if dst != tgt then _ else _) = _ at hrun
      split at hrun
      · simp at hrun
      rename_i hto
      split at hrun
      · simp at hrun
      rename_i hop
      obtain ⟨b1, hb1, hrun⟩ := bind_inv hrun
      by_cases heq : j = b.val
      · subst heq
        have hc8_eq : classes.val[b.val] = c8 :=
          Option.some.inj (by rw [← read_inv hc8, List.getElem?_eq_getElem hj])
        have hcast : (UScalar.cast .Usize c8).val = c8.val := by
          rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
          simp [UScalarTy.numBits]
        have hcell_val : cell.val = base.val + c8.val := by
          rw [add_inv hcell, hcast]
        have hto_eq : dst = tgt := eq_of_not_bne hto
        have hop_eq : op = cmd := eq_of_not_bne hop
        subst hto_eq hop_eq
        refine ⟨b, cell, dst, op, rfl, ?_, by rw [hc8_eq]; exact hcell_val, hread, hexp⟩
        rw [hc8_eq, ← hcast]; scalar_tac
      · exact ih (classes.val.length - b1.val) (by have := next_inv hb1; omega) b1 rfl hrun j hj
          (by have := next_inv hb1; omega)
  exact hdec (classes.val.length - b.val) b rfl run

/-- Panic-free analogue of `Readback.row` for `cells::check_row`. -/
theorem check_row_sound {R E : Type}
    (reader : Readback.Lookup R) (edge : Readback.Lookup E)
    (base width : Usize) (classes : Slice U8) (finish : Usize) (read : R) (expected : E)
    (run : cells.check_row reader edge base width classes finish read expected = .ok true) :
    (∃ index : Usize, index.val = base.val + width.val ∧
      reader.call read index = .ok (finish, 0#usize)) ∧
    ∀ j (hj : j < classes.val.length),
      ∃ b index dest op : Usize, b.val = j ∧
        classes.val[j].val < width.val ∧ index.val = base.val + classes.val[j].val ∧
        reader.call read index = .ok (dest, op) ∧ edge.call expected b = .ok (dest, op) := by
  unfold cells.check_row at run
  obtain ⟨_, _, run1⟩ := bind_inv run
  split at run1
  · simp at run1
  obtain ⟨idx, hidx, run2⟩ := bind_inv run1
  obtain ⟨⟨endv, op⟩, hread, run3⟩ := bind_inv run2
  change (if endv != finish then _ else _) = _ at run3
  split at run3
  · simp at run3
  rename_i hend
  split at run3
  · simp at run3
  rename_i hop
  have hend_eq : endv = finish := eq_of_not_bne hend
  have hop_eq : op = 0#usize := eq_of_not_bne hop
  subst hend_eq hop_eq
  exact ⟨⟨idx, add_inv hidx, hread⟩,
    fun j hj => check_row_loop_sound reader edge base width classes read expected 0#usize run3 j hj (Nat.zero_le _)⟩

private theorem check_table_locs_loop_sound {T0 T1 T2 : Type}
    {fTable : core.ops.function.Fn T0 Usize Bool}
    {fTerm : core.ops.function.Fn T1 Usize Bool}
    {fFin : core.ops.function.Fn T2 (Usize × Usize) Bool}
    {cTable : T0} {cTerm : T1} {cFin : T2}
    {tableOf : Usize → Bool} {termOf : Usize → Bool} {finMatch : Usize → Usize → Bool}
    (hTable : ∀ i b, fTable.call cTable i = .ok b → b = tableOf i)
    (hTerm : ∀ i b, fTerm.call cTerm i = .ok b → b = termOf i)
    (hFin : ∀ i e b, fFin.call cFin (i, e) = .ok b → b = finMatch i e)
    (locCount rowCount stride count finishCount : Usize)
    (index rowLoc : Slice Usize) (i : Usize)
    (run : cells.check_table_locs_loop fTable fTerm fFin locCount rowCount stride count
      finishCount index rowLoc cTable cTerm cFin i = .ok true) :
    ∀ (l : Usize), i.val ≤ l.val → l.val < locCount.val → tableOf l = true →
      ∃ addr : Usize, index.val[l.val]? = some addr ∧
        (addr.val < count.val →
          termOf l = false ∧
          addr.val % stride.val = 0 ∧
          addr.val / stride.val < rowCount.val ∧
          rowLoc.val[addr.val / stride.val]? = some l) ∧
        (count.val ≤ addr.val →
          termOf l = true ∧
          addr.val - count.val < finishCount.val ∧
          ∃ exit : Usize, exit.val = addr.val - count.val ∧ finMatch l exit = true) := by
  have hdec : ∀ d (i : Usize), locCount.val - i.val = d →
      cells.check_table_locs_loop fTable fTerm fFin locCount rowCount stride count
        finishCount index rowLoc cTable cTerm cFin i = .ok true →
      ∀ (l : Usize), i.val ≤ l.val → l.val < locCount.val → tableOf l = true →
        ∃ addr : Usize, index.val[l.val]? = some addr ∧
          (addr.val < count.val →
            termOf l = false ∧
            addr.val % stride.val = 0 ∧
            addr.val / stride.val < rowCount.val ∧
            rowLoc.val[addr.val / stride.val]? = some l) ∧
          (count.val ≤ addr.val →
            termOf l = true ∧
            addr.val - count.val < finishCount.val ∧
            ∃ exit : Usize, exit.val = addr.val - count.val ∧ finMatch l exit = true) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hd hrun l hli hl htl
      rw [cells.check_table_locs_loop.eq_def] at hrun
      have hilt : i < locCount := by scalar_tac
      simp only [ite_eq_left hilt] at hrun
      obtain ⟨bt, hbt, hrun⟩ := bind_inv hrun
      have hbteq := hTable i bt hbt
      cases bt with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
        by_cases heq : l = i
        · subst heq; rw [← hbteq] at htl; cases htl
        · have hne : l.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
          exact ih (locCount.val - i1.val) (by have := next_inv hi1; omega) i1 rfl hrun l
            (by have := next_inv hi1; omega) hl htl
      | true =>
        simp only [ite_true] at hrun
        obtain ⟨addr, haddr, hrun⟩ := bind_inv hrun
        split at hrun
        · rename_i hlt_count
          obtain ⟨bterm, hbterm, hrun⟩ := bind_inv hrun
          cases bterm with
          | true => simp at hrun
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨rem, hrem, hrun⟩ := bind_inv hrun
            split at hrun
            · simp at hrun
            rename_i hrem0
            obtain ⟨row, hrow, hrun⟩ := bind_inv hrun
            split at hrun
            · simp at hrun
            rename_i hrow_lt
            obtain ⟨rl, hrl, hrun⟩ := bind_inv hrun
            split at hrun
            · simp at hrun
            rename_i hrl_eq
            obtain ⟨i3, hi3, hrun⟩ := bind_inv hrun
            by_cases heq : l = i
            · subst heq
              have hremv : rem.val = addr.val % stride.val := (rem_inv hrem).2
              have hrowv : row.val = addr.val / stride.val := (div_inv hrow).2
              have hrem_zero : rem = 0#usize := eq_of_not_bne hrem0
              have hrl_i : rl = l := eq_of_not_bne hrl_eq
              have haddr_lt : addr.val < count.val := lt_val_of_lt hlt_count
              have hrow_lt' : row.val < rowCount.val := lt_val_of_not_ge hrow_lt
              subst rl
              refine ⟨addr, read_inv haddr, fun _ => ?_, fun hge => by omega⟩
              exact ⟨(hTerm l false hbterm).symm,
                     by rw [← hremv, hrem_zero]; rfl,
                     by rw [← hrowv]; exact hrow_lt',
                     by rw [← hrowv]; exact read_inv hrl⟩
            · have hne : l.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
              exact ih (locCount.val - i3.val) (by have := next_inv hi3; omega) i3 rfl hrun l
                (by have := next_inv hi3; omega) hl htl
        · rename_i hge_count
          obtain ⟨exit, hexit, hrun⟩ := bind_inv hrun
          obtain ⟨bterm, hbterm, hrun⟩ := bind_inv hrun
          cases bterm with
          | false => simp at hrun
          | true =>
            simp only [ite_true] at hrun
            split at hrun
            · simp at hrun
            rename_i hexit_lt
            obtain ⟨bfin, hbfin, hrun⟩ := bind_inv hrun
            cases bfin with
            | false => simp at hrun
            | true =>
              simp only [ite_true] at hrun
              obtain ⟨i1, hi1, hrun⟩ := bind_inv hrun
              by_cases heq : l = i
              · subst heq
                have hexitv : exit.val = addr.val - count.val := (sub_inv hexit).2
                have haddr_ge : count.val ≤ addr.val := le_val_of_not_lt hge_count
                have hexit_lt' : exit.val < finishCount.val := lt_val_of_not_ge hexit_lt
                refine ⟨addr, read_inv haddr, fun hlt => by omega, fun _ => ?_⟩
                exact ⟨(hTerm l true hbterm).symm,
                       by rw [← hexitv]; exact hexit_lt',
                       exit, hexitv, (hFin l exit true hbfin).symm⟩
              · have hne : l.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
                exact ih (locCount.val - i1.val) (by have := next_inv hi1; omega) i1 rfl hrun l
                  (by have := next_inv hi1; omega) hl htl
  exact hdec (locCount.val - i.val) i rfl run

/-- Discharges packed table address assignment (`PackedRows.Rows` `{terminal,
    direct, lookup}` without `assert!` or `std::ptr::eq`). -/
theorem check_addresses_sound {T0 T1 T2 : Type}
    {fTable : core.ops.function.Fn T0 Usize Bool}
    {fTerm : core.ops.function.Fn T1 Usize Bool}
    {fFin : core.ops.function.Fn T2 (Usize × Usize) Bool}
    {cTable : T0} {cTerm : T1} {cFin : T2}
    {tableOf : Usize → Bool} {termOf : Usize → Bool} {finMatch : Usize → Usize → Bool}
    (hTable : ∀ i b, fTable.call cTable i = .ok b → b = tableOf i)
    (hTerm : ∀ i b, fTerm.call cTerm i = .ok b → b = termOf i)
    (hFin : ∀ i e b, fFin.call cFin (i, e) = .ok b → b = finMatch i e)
    {locCount rowCount stride finishCount : Usize} {index rowLoc : Slice Usize}
    (run : cells.check_addresses fTable fTerm fFin locCount rowCount stride finishCount
      index rowLoc cTable cTerm cFin = .ok true) :
    0 < stride.val ∧
    index.val.length = locCount.val ∧
    rowLoc.val.length = rowCount.val ∧
    ∀ (l : Usize), l.val < locCount.val → tableOf l = true →
      ∃ addr : Usize, index.val[l.val]? = some addr ∧
        (rowCount.val * stride.val ≤ addr.val ↔ termOf l = true) ∧
        (addr.val < rowCount.val * stride.val →
          addr.val % stride.val = 0 ∧
          addr.val / stride.val < rowCount.val ∧
          rowLoc.val[addr.val / stride.val]? = some l) ∧
        (rowCount.val * stride.val ≤ addr.val →
          addr.val - rowCount.val * stride.val < finishCount.val ∧
          ∃ exit : Usize, exit.val = addr.val - rowCount.val * stride.val ∧ finMatch l exit = true) := by
  unfold cells.check_addresses at run
  split at run
  · simp at run
  rename_i hstr_ne
  have hstr_pos : 0 < stride.val := by
    by_contra h0
    exact hstr_ne (UScalar.eq_of_val_eq (by change stride.val = 0; omega))
  dsimp only at run
  split at run
  · simp at run
  rename_i hidx_len
  split at run
  · simp at run
  rename_i hrl_len
  obtain ⟨maxRows, _, run⟩ := bind_inv run
  split at run
  · simp at run
  obtain ⟨count, hcount, run⟩ := bind_inv run
  obtain ⟨_, _, run⟩ := bind_inv run
  split at run
  · simp at run
  obtain ⟨brows, _, run⟩ := bind_inv run
  cases brows with
  | false => simp at run
  | true =>
    simp only [↓reduceIte] at run
    have hcount_val : count.val = rowCount.val * stride.val := mul_inv hcount
    have hlocs := check_table_locs_loop_sound hTable hTerm hFin locCount rowCount stride
      count finishCount index rowLoc 0#usize run
    refine ⟨hstr_pos,
            by have : index.len = locCount := eq_of_not_bne hidx_len; exact congrArg UScalar.val this,
            by have : rowLoc.len = rowCount := eq_of_not_bne hrl_len; exact congrArg UScalar.val this,
            fun l hl htl => ?_⟩
    obtain ⟨addr, haddr, hbelow, habove⟩ := hlocs l (by simp) hl htl
    rw [hcount_val] at hbelow habove
    refine ⟨addr, haddr, ?_, fun h => (hbelow h).2, fun h => (habove h).2⟩
    constructor
    · intro hge; exact (habove hge).1
    · intro ht
      by_contra hlt
      have hf := (hbelow (by omega)).1
      rw [hf] at ht; cases ht

/-! ## 6. Native Byte-Range Grouping (`selectors::ranges::check_groups`) -/

private theorem check_arm_keys_loop_sound (keys : Slice Usize) (first width : Usize) :
    ∀ d (i prev : Usize), keys.val.length - i.val = d →
      selectors.ranges.check_arm_keys_loop keys first width i prev = .ok true →
      (∀ k (hk : k < keys.val.length), i.val ≤ k →
        first.val ≤ keys.val[k].val ∧ keys.val[k].val < first.val + width.val) ∧
      (∀ k (hk : k < keys.val.length), i.val ≤ k →
        (i.val < k → keys.val[k - 1].val < keys.val[k].val) ∧
        (0 < i.val → k = i.val → prev.val < keys.val[k].val)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i prev hd hrun
    rw [selectors.ranges.check_arm_keys_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      have hbi : keys.val[i.val]'(by scalar_tac) = b :=
        Option.some.inj (by rw [← read_inv hb, List.getElem?_eq_getElem (by scalar_tac)])
      split at hrun
      · simp at hrun
      rename_i hge
      obtain ⟨diff, hdiff, hrun⟩ := bind_inv hrun
      have hdiffv : diff.val = b.val - first.val := (sub_inv hdiff).2
      split at hrun
      · simp at hrun
      rename_i hdiff_lt
      have hb_in : first.val ≤ b.val ∧ b.val < first.val + width.val := by scalar_tac
      have step : (0 < i.val → prev.val < b.val) ∧
          ∃ i2 : Usize, i2.val = i.val + 1 ∧
            selectors.ranges.check_arm_keys_loop keys first width i2 b = .ok true := by
        split at hrun
        · rename_i hpos
          split at hrun
          · simp at hrun
          rename_i hgt
          obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
          exact ⟨fun _ => by scalar_tac, i2, next_inv hi2, hrun⟩
        · rename_i hzero
          obtain ⟨i2, hi2, hrun⟩ := bind_inv hrun
          exact ⟨fun hpos => by scalar_tac, i2, next_inv hi2, hrun⟩
      obtain ⟨hprev_lt, i2, hi2v, hrun2⟩ := step
      have hrec := ih (keys.val.length - i2.val) (by scalar_tac) i2 b rfl hrun2
      refine ⟨?_, ?_⟩
      · intro k hk hge'
        by_cases hki : k = i.val
        · subst hki; rw [hbi]; exact hb_in
        · exact hrec.1 k hk (by omega)
      · intro k hk hge'
        refine ⟨fun hgt => ?_, fun hpos hki => by subst hki; rw [hbi]; exact hprev_lt hpos⟩
        by_cases hki2 : k = i.val + 1
        · subst hki2
          have := (hrec.2 (i.val + 1) hk (by omega)).2 (by omega) (by omega)
          simpa [hbi] using this
        · exact (hrec.2 k hk (by omega)).1 (by omega)
    · simp at hrun
      exact ⟨fun k hk hge => by scalar_tac,
             fun k hk hge => by scalar_tac⟩

private theorem check_arm_keys_sound {keys : Slice Usize} {first width : Usize}
    (h : selectors.ranges.check_arm_keys keys first width = .ok true) :
    keys.val ≠ [] ∧ StrictlyAscending keys ∧
    ∀ b ∈ keys.val, first.val ≤ b.val ∧ b.val < first.val + width.val := by
  unfold selectors.ranges.check_arm_keys at h
  obtain ⟨empty, hempty, h⟩ := bind_inv h
  cases empty with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hne : keys.val ≠ [] := by
      have hlen := is_empty_inv hempty
      intro hnil
      simp [hnil] at hlen
    have hall := check_arm_keys_loop_sound keys first width keys.val.length 0#usize 0#usize (by simp) h
    refine ⟨hne, ?_, ?_⟩
    · intro i j x y hij hx hy
      have hi : i < keys.val.length := (List.getElem?_eq_some_iff.mp hx).1
      have hj : j < keys.val.length := (List.getElem?_eq_some_iff.mp hy).1
      have hx' : keys.val[i] = x := Option.some.inj (by rw [← hx, List.getElem?_eq_getElem hi])
      have hy' : keys.val[j] = y := Option.some.inj (by rw [← hy, List.getElem?_eq_getElem hj])
      rw [← hx', ← hy']
      clear hx hy hx' hy' x y
      induction j with
      | zero => omega
      | succ j ih =>
        have hstep := (hall.2 (j + 1) hj (by simp)).1 (by simp)
        by_cases hprev : i = j
        · subst hprev; exact hstep
        · exact Nat.lt_trans (ih (by omega) (by omega)) hstep
    · intro b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
      exact hall.1 k hk (by simp)

private theorem contains_key_loop_iff (keys : Slice Usize) (target : Usize) :
    ∀ d (i : Usize), keys.val.length - i.val = d →
      ∀ res, selectors.ranges.contains_key_loop keys target i = .ok res →
        (res = true ↔ target ∈ keys.val.drop i.val) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd res hrun
    rw [selectors.ranges.contains_key_loop.eq_def] at hrun
    dsimp only at hrun
    split at hrun
    · rename_i hlt
      obtain ⟨v, hv, hrun⟩ := bind_inv hrun
      have hi_lt : i.val < keys.val.length := by scalar_tac
      have hdrop : keys.val.drop i.val = v :: keys.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi_lt]
        have : keys.val[i.val] = v :=
          Option.some.inj (by rw [← read_inv hv, List.getElem?_eq_getElem hi_lt])
        rw [this]
      rw [hdrop]
      split at hrun
      · rename_i heq
        simp at hrun; subst hrun heq
        simp
      · rename_i hne
        obtain ⟨i3, hi3, hrun⟩ := bind_inv hrun
        have hi3v : i3.val = i.val + 1 := next_inv hi3
        have hrec := ih (keys.val.length - i3.val) (by omega) i3 rfl res hrun
        rw [hi3v] at hrec
        rw [hrec]
        simp [Ne.symm hne]
    · simp at hrun; subst hrun
      have : keys.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      simp [this]

private theorem contains_key_iff (keys : Slice Usize) (target : Usize) (res : Bool)
    (h : selectors.ranges.contains_key keys target = .ok res) :
    res = true ↔ target.val ∈ keys.val.map UScalar.val := by
  have h1 := contains_key_loop_iff keys target keys.val.length 0#usize (by simp) res h
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at h1
  rw [h1]
  constructor
  · intro hm; exact List.mem_map.mpr ⟨target, hm, rfl⟩
  · intro hm; obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm; exact UScalar.eq_of_val_eq heq ▸ hx

private theorem find_arm_loop_choose {L T1 : Type}
    {fKeys : core.ops.function.Fn T1 Usize (Slice Usize)} {cKeys : T1}
    (arms : List (NativeProof.Arm L)) (fallback : L × Command)
    (armCount : Usize) (hlen : arms.length = armCount.val)
    (hKeys : ∀ (a : Usize) (ha : a.val < arms.length) (s : Slice Usize),
      fKeys.call cKeys a = .ok s → s = arms[a.val].keys)
    (byte : Usize) :
    ∀ d (a : Usize), armCount.val - a.val = d →
      ∀ res, selectors.ranges.find_arm_loop fKeys armCount cKeys byte a = .ok res →
        match res with
        | some idx =>
          ∃ hi : idx.val < arms.length,
            NativeProof.choose byte.val fallback (arms.drop a.val) = arms[idx.val].action
        | none =>
          NativeProof.choose byte.val fallback (arms.drop a.val) = fallback := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a hd res hrun
    rw [selectors.ranges.find_arm_loop.eq_def] at hrun
    split at hrun
    · rename_i hlt
      have ha_lt : a.val < armCount.val := by scalar_tac
      have ha : a.val < arms.length := by omega
      obtain ⟨s, hs, hrun⟩ := bind_inv hrun
      have hseq := hKeys a ha s hs
      obtain ⟨b, hb, hrun⟩ := bind_inv hrun
      have hiff := contains_key_iff s byte b hb
      rw [hseq] at hiff
      rw [List.drop_eq_getElem_cons ha]
      unfold NativeProof.choose
      rw [NativeProof.Arm.expand]
      cases b with
      | true =>
        simp at hrun; subst hrun
        have hmem : byte.val ∈ NativeProof.labels arms[a.val] := hiff.mp rfl
        refine ⟨ha, ?_⟩
        simp only [hmem, ↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨a1, ha1, hrun⟩ := bind_inv hrun
        have ha1v : a1.val = a.val + 1 := next_inv ha1
        have hnot : byte.val ∉ NativeProof.labels arms[a.val] := by
          intro hmem; exact absurd (hiff.mpr hmem) (by decide)
        simp only [hnot, ↓reduceIte]
        have hrec := ih (armCount.val - a1.val) (by omega) a1 rfl res hrun
        simpa [ha1v] using hrec
    · simp at hrun; subst hrun
      have : arms.drop a.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      simp [this, NativeProof.choose]

private theorem check_all_arms_loop_sound {T1 : Type}
    {fKeys : core.ops.function.Fn T1 Usize (Slice Usize)} {cKeys : T1}
    (first width armCount a : Usize)
    (h : selectors.ranges.check_all_arms_loop fKeys first width armCount cKeys a = .ok true) :
    ∀ (idx : Usize), a.val ≤ idx.val → idx.val < armCount.val →
      ∃ keys : Slice Usize, fKeys.call cKeys idx = .ok keys ∧
        keys.val ≠ [] ∧ StrictlyAscending keys ∧
        ∀ b ∈ keys.val, first.val ≤ b.val ∧ b.val < first.val + width.val := by
  have hdec : ∀ d (a : Usize), armCount.val - a.val = d →
      selectors.ranges.check_all_arms_loop fKeys first width armCount cKeys a = .ok true →
      ∀ (idx : Usize), a.val ≤ idx.val → idx.val < armCount.val →
        ∃ keys : Slice Usize, fKeys.call cKeys idx = .ok keys ∧
          keys.val ≠ [] ∧ StrictlyAscending keys ∧
          ∀ b ∈ keys.val, first.val ≤ b.val ∧ b.val < first.val + width.val := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a hd hrun idx ha hlt
      rw [selectors.ranges.check_all_arms_loop.eq_def] at hrun
      have halt : a < armCount := by scalar_tac
      simp only [ite_eq_left halt] at hrun
      obtain ⟨s, hs, hrun⟩ := bind_inv hrun
      obtain ⟨ok, hok, hrun⟩ := bind_inv hrun
      cases ok with
      | false => simp at hrun
      | true =>
        simp only [ite_true] at hrun
        obtain ⟨a1, ha1, hrun⟩ := bind_inv hrun
        by_cases heq : idx = a
        · subst heq
          exact ⟨s, hs, check_arm_keys_sound hok⟩
        · have hne : idx.val ≠ a.val := fun hv => heq (UScalar.eq_of_val_eq hv)
          exact ih (armCount.val - a1.val) (by have := next_inv ha1; omega) a1 rfl hrun idx
            (by have := next_inv ha1; omega) hlt
  exact hdec (armCount.val - a.val) a rfl h

private theorem check_all_bytes_loop_sound {L T1 T2 T3 : Type}
    {fKeys : core.ops.function.Fn T1 Usize (Slice Usize)}
    {fMatch : core.ops.function.Fn T2 (Usize × Usize) Bool}
    {fFall : core.ops.function.Fn T3 Usize Bool}
    {cKeys : T1} {cMatch : T2} {cFall : T3}
    (arms : List (NativeProof.Arm L)) (fallback : L × Command) (expected : Nat → L × Command)
    (first width armCount : Usize) (hlen : arms.length = armCount.val)
    (hKeys : ∀ (a : Usize) (ha : a.val < arms.length) (s : Slice Usize),
      fKeys.call cKeys a = .ok s → s = arms[a.val].keys)
    (hMatch : ∀ (idx : Usize) (hi : idx.val < arms.length) (k : Usize),
      fMatch.call cMatch (idx, k) = .ok true → arms[idx.val].action = expected k.val)
    (hFall : ∀ (k : Usize), fFall.call cFall k = .ok true → fallback = expected k.val)
    (k : Usize)
    (h : selectors.ranges.check_all_bytes_loop fKeys fMatch fFall first width armCount
      cKeys cMatch cFall k = .ok true) :
    ∀ c, k.val ≤ c → c < width.val →
      NativeProof.choose (first.val + c) fallback arms = expected c := by
  have hdec : ∀ d (k : Usize), width.val - k.val = d →
      selectors.ranges.check_all_bytes_loop fKeys fMatch fFall first width armCount
        cKeys cMatch cFall k = .ok true →
      ∀ c, k.val ≤ c → c < width.val →
        NativeProof.choose (first.val + c) fallback arms = expected c := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k hd hrun c hkc hc
      rw [selectors.ranges.check_all_bytes_loop.eq_def] at hrun
      have hklt : k < width := by scalar_tac
      simp only [ite_eq_left hklt] at hrun
      obtain ⟨byte, hbyte, hrun⟩ := bind_inv hrun
      obtain ⟨res, hres, hrun⟩ := bind_inv hrun
      have hbytev : byte.val = first.val + k.val := add_inv hbyte
      have hfind := find_arm_loop_choose arms fallback armCount hlen hKeys byte
        armCount.val 0#usize (by simp) res hres
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at hfind
      cases res with
      | none =>
        simp only at hrun
        obtain ⟨ok, hok, hrun⟩ := bind_inv hrun
        cases ok with
        | false => simp at hrun
        | true =>
          simp only [ite_true] at hrun
          obtain ⟨k1, hk1, hrun⟩ := bind_inv hrun
          by_cases heq : c = k.val
          · subst heq
            rw [← hbytev, hfind]
            exact hFall k hok
          · exact ih (width.val - k1.val) (by have := next_inv hk1; omega) k1 rfl hrun c
              (by have := next_inv hk1; omega) hc
      | some idx =>
        simp only at hrun
        obtain ⟨ok, hok, hrun⟩ := bind_inv hrun
        cases ok with
        | false => simp at hrun
        | true =>
          simp only [ite_true] at hrun
          obtain ⟨k1, hk1, hrun⟩ := bind_inv hrun
          by_cases heq : c = k.val
          · subst heq
            obtain ⟨hi, hch⟩ := hfind
            rw [← hbytev, hch]
            exact hMatch idx hi k hok
          · exact ih (width.val - k1.val) (by have := next_inv hk1; omega) k1 rfl hrun c
              (by have := next_inv hk1; omega) hc
  exact hdec (width.val - k.val) k rfl h

/-- Discharges `BTreeMap` grouping and `max_by_key` fallback selection in both
    plain (`emit.rs`) and tagged (`tagged/emit.rs`) native emitters: every byte
    `first + k` (`k < width`) decodes via `NativeProof.choose` to `expected k`,
    and every arm's keys are non-empty, strictly ascending, and `< Usize.max`. -/
theorem check_groups_choose {L T1 T2 T3 : Type}
    {fKeys : core.ops.function.Fn T1 Usize (Slice Usize)}
    {fMatch : core.ops.function.Fn T2 (Usize × Usize) Bool}
    {fFall : core.ops.function.Fn T3 Usize Bool}
    {cKeys : T1} {cMatch : T2} {cFall : T3}
    (arms : List (NativeProof.Arm L)) (fallback : L × Command) (expected : Nat → L × Command)
    (first width armCount : Usize) (hlen : arms.length = armCount.val)
    (hKeys : ∀ (a : Usize) (ha : a.val < arms.length) (s : Slice Usize),
      fKeys.call cKeys a = .ok s → s = arms[a.val].keys)
    (hMatch : ∀ (idx : Usize) (hi : idx.val < arms.length) (k : Usize),
      fMatch.call cMatch (idx, k) = .ok true → arms[idx.val].action = expected k.val)
    (hFall : ∀ (k : Usize), fFall.call cFall k = .ok true → fallback = expected k.val)
    (check : selectors.ranges.check_groups fKeys fMatch fFall first width armCount
      cKeys cMatch cFall = .ok true) :
    (∀ (a : Usize) (ha : a.val < arms.length),
      arms[a.val].keys.val ≠ [] ∧ StrictlyAscending arms[a.val].keys ∧
      ∀ b ∈ arms[a.val].keys.val, first.val ≤ b.val ∧ b.val < first.val + width.val ∧ b.val < Usize.max) ∧
    (∀ k, k < width.val → NativeProof.choose (first.val + k) fallback arms = expected k) := by
  unfold selectors.ranges.check_groups at check
  obtain ⟨lim, hlim, check⟩ := bind_inv check
  split at check
  · simp at check
  rename_i hfirst_le
  have hlimv : lim.val = Usize.max - width.val := by
    have := (sub_inv hlim).2
    simpa [core.num.Usize.MAX] using this
  have hsum_le : first.val + width.val ≤ Usize.max := by scalar_tac
  obtain ⟨ok1, hok1, check⟩ := bind_inv check
  cases ok1 with
  | false => simp at check
  | true =>
    simp only [ite_true] at check
    have harms := check_all_arms_loop_sound first width armCount 0#usize hok1
    have hbytes := check_all_bytes_loop_sound arms fallback expected first width armCount hlen
      hKeys hMatch hFall 0#usize check
    refine ⟨fun a ha => ?_, fun k hk => hbytes k (by simp) hk⟩
    obtain ⟨s, hs, hne, hasc, hbound⟩ := harms a (by simp) (by omega)
    have hseq := hKeys a ha s hs
    subst hseq
    exact ⟨hne, hasc, fun b hb => by
      obtain ⟨hlo, hhi⟩ := hbound b hb
      exact ⟨hlo, hhi, by omega⟩⟩

#print axioms aligned_of_sublist
#print axioms checked_live_at_finish
#print axioms checked_live_before_step
#print axioms checked_live_cursor
#print axioms is_terminal_sound
#print axioms max_count_sound
#print axioms check_partition_layout
#print axioms check_row_sound
#print axioms check_addresses_sound
#print axioms check_groups_choose

end GateStudy.HostCheckProof
