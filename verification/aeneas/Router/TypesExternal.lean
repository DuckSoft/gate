import Aeneas

/- Only lookup and the mutable entry API are used here. The back
   function of entry retains the key and the rest of the dictionary. -/
namespace alloc.collections.btree.map
abbrev BTreeMap (K V _A : Type) := K → Aeneas.Std.Result (Option V)
abbrev entry.OccupiedEntry (_K V _A : Type) := V
abbrev entry.VacantEntry (_K _V _A : Type) := Unit
end alloc.collections.btree.map
