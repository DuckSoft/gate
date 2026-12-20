import Plain.ClassScan
import Plain.SelectIds
import Shared.ModuleProof
import Emit.TableText

open Aeneas Aeneas.Std Aeneas.Std.WP GateStudy.Loops GateStudy.WalkVec
open GateStudy.TargetProof GateStudy.ModuleProof
namespace GateStudy.Driver

abbrev zeros := Aeneas.Std.Array.repeat 256#usize 0#u8

private theorem copyBack (s : Slice U8) (len : s.val.length = 256) :
    (zeros.from_slice s).to_slice = s := by
  apply Slice.ext
  simp only [Aeneas.Std.Array.to_slice,Slice.from_val]
  exact Aeneas.Std.Array.from_slice_val _ _ len

private theorem deref {T : Type} (v : Vec T) : v.deref = v.slice := by
  apply Slice.ext
  simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]

private theorem limit {x : Usize} (run : state.TABLE_CELL_LIMIT = .ok x) :
    x.val = 4 * 1024 * 1024 := by
  unfold state.TABLE_CELL_LIMIT at run
  obtain ⟨y,t,run⟩ := bind_inv run
  rw [StateProof.mul run,StateProof.mul t]
  rfl

theorem fresh : zeros.to_slice.val.length = 256 ∧ ∀ x ∈ zeros.to_slice.val, x.val = 0 := by
  simp only [Aeneas.Std.Array.to_slice,Slice.from_val,zeros,Aeneas.Std.Array.repeat_val,
    List.length_replicate,List.mem_replicate]
  exact ⟨rfl,fun x h => by rw [h.2];rfl⟩

structure Writes (rows : States) (flags : Slice Bool) (os : Vec Usize) (text : String) where
  ids : Vec Usize
  keys : Slice U8
  reps : Vec Usize
  count : Usize
  tag : Usize
  blank : Words
  before : Addresses
  after : Addresses
  data : Vec Usize
  selected : state.selected flags = .ok ids
  used : ids.val ≠ []
  classify : state.columns ColumnProof.intern rows ids.slice zeros.to_slice
    (alloc.vec.Vec.new Usize) (fun _ => none) = .ok (keys,reps)
  size : count.val = ids.val.length * (reps.val.length + 1)
  capacity : count.val ≤ 4 * 1024 * 1024
  flag : selectors.table_tag count = .ok tag
  fresh : ∀ x ∈ before.val, x = none
  targets : state.targets rows ids.slice reps.len tag blank before = .ok (os.slice,after)
  cells : state.cells rows ids.slice reps.slice after (alloc.vec.Vec.new Usize) = .ok data
  printed : selectors.plain_table buffer "" keys data.slice reps.len tag = .ok text

inductive Output (rows : States) (flags : Slice Bool) : Option (Vec Usize) → String → Prop where
  | empty {os} (absent : ∀ q : Usize, flags.val[q.val]? ≠ some true) :
      Output rows flags (some os) ""
  | native {os text} (w : Writes rows flags os text) (root : flags.val[0]? = some false) :
      Output rows flags (some os) text
  | direct {os text} (w : Writes rows flags os text) (root : flags.val[0]? = some true) :
      Output rows flags none (text ++ "table(path, 0)\n")

variable {rows : States} {flags : Slice Bool} {os : Option (Vec Usize)} {text : String}

theorem table (run : state.table buffer ColumnProof.intern rows flags "" (fun _ => none) =
      .ok (.Ok os,text)) :
    Output rows flags os text := by
  unfold state.table at run
  obtain ⟨_,_,run⟩ := bind_inv run
  obtain ⟨ids,selected,run⟩ := bind_inv run
  obtain ⟨offsets,_,run⟩ := bind_inv run
  simp only [alloc.vec.Vec.is_empty,bind_ok,decide_eq_true_eq] at run
  split at run
  · rename_i empty
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    apply Output.empty
    intro q
    rw [Ne,← (SelectIds.selected selected).2.1]
    have h : ids.val = [] := by simpa using empty
    simp [h]
  · rename_i used
    simp only [lift,bind_ok,Aeneas.Std.Array.to_slice_mut] at run
    obtain ⟨⟨keys,reps⟩,classify,run⟩ := bind_inv run
    obtain ⟨stride,plus,run⟩ := bind_inv run
    obtain ⟨count,times,run⟩ := bind_inv run
    obtain ⟨cap,lim,run⟩ := bind_inv run
    split at run
    · simp at run
    rename_i le
    obtain ⟨tag,flag,run⟩ := bind_inv run
    obtain ⟨addresses,init,run⟩ := bind_inv run
    obtain ⟨⟨nums,after⟩,targets,run⟩ := bind_inv run
    obtain ⟨data,cells,run⟩ := bind_inv run
    obtain ⟨body,printed,run⟩ := bind_inv run
    obtain ⟨entry,get,run⟩ := bind_inv run
    have initial := alloc.vec.from_elem_global_spec
      (core.option.Option.Insts.CoreCloneClone core.clone.CloneUsize) none rows.len (by rfl)
    rw [init,spec_ok] at initial
    simp only [deref] at classify targets cells printed
    have classLen := (ClassScan.columns fresh.1 fresh.2 (by rfl) classify).1
    rw [copyBack keys classLen] at printed
    let w : Writes rows flags ⟨nums⟩ body :=
      ⟨ids,keys,reps,count,tag,offsets.slice,addresses.slice,after,data,
      selected,by simpa using used,classify,
      by rw [StateProof.mul times,next_inv plus];rfl,
      by rw [← limit lim];simpa using le,flag,
      by change ∀ x ∈ addresses.val, x = none; simp [initial.1],
      targets,cells,printed⟩
    cases entry
    · simp at run
      obtain ⟨rfl,rfl⟩ := run
      exact Output.native w (read_inv get)
    · simp [buffer,EmitterProof.decode_toStr] at run
      obtain ⟨rfl,rfl⟩ := run
      exact Output.direct w (read_inv get)

end GateStudy.Driver
#print axioms GateStudy.Driver.table
