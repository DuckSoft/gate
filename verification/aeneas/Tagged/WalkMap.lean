import Tagged.WalkLink
import Tagged.SlotsProof

open GateStudy.TDFA.Ordered GateStudy.WalkModel
namespace GateStudy.WalkMap

variable {I T U : Type} [DecidableEq I] (code : I → walk.Action I) (b : T) (d : T → U)

theorem decode_run (free seen : List I) (saved : Option (List T)) (xs : Todo I T) :
    Frontier.map (List.map d) (run code b free seen saved xs) =
      run code (d b) free seen (saved.map (List.map d)) (xs.map (thread (List.map d))) := by
  induction free,seen,xs using run.induct code b saved
  case case1 => rw [run]; simp [run,Frontier.map]
  all_goals
    rw [run,List.map_cons,thread,run]
    simp_all only [↓reduceDIte,↓reduceIte,List.map_cons,thread,List.map_set,
      List.map_append,List.map_map,Function.comp_def]
  all_goals first | rfl | assumption | (rename_i ih; rw [← ih]; rfl)


omit [DecidableEq I] in
theorem decoded {o : walk.Output I T} {f : Answer I T}
    (h : Encodes o [] [] f) :
    let g := Frontier.map (List.map d) f
    o.pending.val = g.pending.map Prod.fst ∧
    o.saved = g.saved.isSome ∧
    o.transfer.val.map d = g.pending.flatMap Prod.snd ++ g.saved.getD [] := by
  obtain ⟨xs,ys⟩ := f
  cases ys <;> simp [Encodes] at h <;>
    simp [Frontier.map,thread,h.1,h.2.1,h.2.2,List.flatMap_map,List.map_flatMap,Function.comp_def]

#print axioms GateStudy.WalkMap.decode_run
end GateStudy.WalkMap
