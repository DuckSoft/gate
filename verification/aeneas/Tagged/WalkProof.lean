import Tagged.WalkModel

open Aeneas Aeneas.Std GateStudy.WalkVec GateStudy.WalkModel GateStudy.Loops
namespace GateStudy.WalkProof

variable {I T E F G : Type} [DecidableEq I]

abbrev Inspect (I F E : Type) :=
  core.ops.function.FnMut F (I × Usize × Usize) (core.result.Result (walk.Action I) E)
abbrev Fresh (I G : Type) := core.ops.function.FnMut G I Bool

structure Callbacks (code : I → walk.Action I) (inspect : Inspect I F E) (fresh : Fresh I G) where
  available : F → List I → Prop
  used : G → List I → Prop
  budget : F → Nat
  visit : ∀ {f free q i j a f'}, available f free →
    inspect.call_mut f (q,i,j) = .ok (.Ok a,f') →
    budget f' < budget f ∧ available f' (free.erase q) ∧
      (if q ∈ free then code q else .Skip) = a
  insert : ∀ {g seen i z g'}, used g seen → fresh.call_mut g i = .ok (z,g') →
    (if z then i ∉ seen ∧ used g' (i::seen) else i ∈ seen ∧ used g' seen)

variable {ci : core.marker.Copy I} {ct : core.marker.Copy T}
  {code : I → walk.Action I} {inspect : Inspect I F E} {fresh : Fresh I G}
  (cb : Callbacks code inspect fresh)

set_option maxHeartbeats 1200000 in
theorem loop (pureTags : Pure ct)
    {xs : Stack I T} {saved : Option (Vec T)} {b : T} {f : F} {g : G}
    {p : Vec I} {t : Vec T} {o : walk.Output I T} {free seen : List I}
    (available : cb.available f free) (used : cb.used g seen)
    (h : walk.walk_loop0 ci ct inspect fresh xs saved b f g p t = .ok (.Ok o)) :
    Encodes o p.val t.val (run code b free seen (saved.map alloc.vec.Vec.val) (decode xs)) := by
  rw [walk.walk_loop0.eq_def] at h
  obtain ⟨⟨x,rest⟩,pop,h⟩ := bind_inv h
  cases x with
  | none =>
    have empty : decode xs = [] := by
      simp [walk.alloc.vec.Vec.pop] at pop
      simp [decode,contents,pop.1]
    rw [empty,run]
    cases saved with
    | none =>
      simp at h
      subst o
      simp [Encodes]
    | some v =>
      obtain ⟨a,ex,h⟩ := bind_inv h
      simp at h
      subst o
      simp [Encodes,extend pureTags ex]
  | some pair =>
    obtain ⟨q,tags⟩ := pair
    have first : decode xs = (q,tags.val)::decode rest := by simp [decode,popped pop]
    rw [first,cons]
    obtain ⟨⟨r,f'⟩,call,h⟩ := bind_inv h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok act =>
      obtain ⟨less,av,action⟩ := cb.visit available call
      rw [action]
      simp [core.result.Result.Insts.CoreOpsTry.branch] at h
      cases act with
      | Skip => exact loop pureTags av used h
      | Accept =>
        obtain ⟨a,ex,h⟩ := bind_inv h
        simp at h
        subst o
        simp [step,Encodes,extend pureTags ex]
      | Jump next =>
        obtain ⟨ys,put,h⟩ := bind_inv h
        have ih := loop pureTags av used h
        simpa [step,decode,contents,push put] using ih
      | Write next slot =>
        obtain ⟨⟨u,back⟩,index,h⟩ := bind_inv h
        have w := @written T tags slot u back (by simpa using index) b
        obtain ⟨ys,put,h⟩ := bind_inv h
        have ih := loop pureTags av used h
        simpa [step,decode,contents,push put,w] using ih
      | Split a d =>
        obtain ⟨v,cl,h⟩ := bind_inv h
        obtain ⟨ys,put,h⟩ := bind_inv h
        obtain ⟨zs,put',h⟩ := bind_inv h
        have ih := loop pureTags av used h
        simpa [step,decode,contents,push put,push put',cloned pureTags cl] using ih
      | Union alts =>
        obtain ⟨ys,altsRun,h⟩ := bind_inv h
        have ih := loop pureTags av used h
        simpa [step,decode,union pureTags altsRun,Function.comp_def] using ih
      | Consume next =>
        obtain ⟨⟨z,g'⟩,ins,h⟩ := bind_inv h
        have ok := cb.insert used ins
        cases z <;> simp at ok h
        · simpa [step,ok.1] using loop pureTags av ok.2 h
        · obtain ⟨p',put,h⟩ := bind_inv h
          obtain ⟨t',ex,h⟩ := bind_inv h
          have ih := loop pureTags av ok.2 h
          simpa [step,ok.1,Encodes,push put,extend pureTags ex] using ih
termination_by cb.budget f
decreasing_by all_goals exact less

theorem correct (pureTags : Pure ct)
    {xs : Stack I T} {saved : Option (Vec T)} {b : T} {f : F} {g : G}
    {o : walk.Output I T} {free : List I}
    (available : cb.available f free) (unused : cb.used g [])
    (h : walk.walk ci ct inspect fresh xs saved b f g = .ok (.Ok o)) :
    Encodes o [] [] (run code b free [] (saved.map alloc.vec.Vec.val) (decode xs)) := by
  unfold walk.walk at h
  simpa using loop cb pureTags available unused h

#print axioms GateStudy.WalkProof.correct

end GateStudy.WalkProof
