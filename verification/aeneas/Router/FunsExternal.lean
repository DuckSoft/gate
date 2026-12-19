import Generator.FunsExternal
import Router.Types
open Aeneas Aeneas.Std

namespace GateStudy
/-- The standard Option clone adapter. The address vector is initialized
    with None, so allocation does not clone a payload. -/
def core.option.Option.Insts.CoreCloneClone.clone
    {T : Type} (c : core.clone.Clone T) : Option T → Result (Option T)
  | none => .ok none
  | some x => do let y ← c.clone x; Result.ok (some y)
end GateStudy

open GateStudy

namespace alloc.collections.btree.map

def BTreeMapKVGlobal.new (K V : Type) : Result (BTreeMap K V alloc.alloc.Global) :=
  .ok (fun _ => .ok none)

abbrev Slot := GateStudy.alloc.collections.btree.map.entry.Entry

def writeBack {K V A : Type} (ord : core.cmp.Ord K) (map : BTreeMap K V A)
    (key : K) (e : Slot K V A) : BTreeMap K V A := fun k => do
  let order ← ord.cmp k key
  match order with
  | .eq => Result.ok (match e with | .Vacant _ => none | .Occupied v => some v)
  | _ => map k

def BTreeMap.entry {K V A : Type} (_alloc : core.alloc.AllocatorClone A)
    (ord : core.cmp.Ord K) (map : BTreeMap K V A) (key : K) :
    Result (Slot K V A × (Slot K V A → BTreeMap K V A)) := do
  let current ← map key
  Result.ok (current.elim (.Vacant ()) .Occupied,writeBack ord map key)

def entry.Entry.or_default {K V A : Type} (_ord : core.cmp.Ord K)
    (d : core.default.Default V) (_alloc : core.alloc.AllocatorClone A) :
    Slot K V A → Result (V × (V → Slot K V A))
  | .Vacant _ => do let v ← d.default; Result.ok (v,.Occupied)
  | .Occupied v => .ok (v,.Occupied)

end alloc.collections.btree.map

def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type) :
    Result (alloc.vec.Vec T) := .ok (alloc.vec.Vec.new T)
