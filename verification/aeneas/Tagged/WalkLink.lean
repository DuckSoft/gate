import Tagged.WalkBytes

open GateStudy.TDFA GateStudy.TDFA.Ordered GateStudy.WalkFan
open GateStudy.WalkModel
namespace GateStudy.WalkLink

variable {I T B : Type} (owner : I → I) (dst : I → Op I B)
    (bank : B → List T) (b : T)

/-- Local instruction correspondence at one input boundary. Only the
    roots of binary expansions can be named by the Rust interpreter. -/
def Instruction (q : I) : walk.Action I → Prop
  | .Skip => WalkBytes.Lookup owner dst q none
  | .Accept => dst q = .accept
  | .Jump i => owner i = i ∧ dst q = .jump i id
  | .Write i j => owner i = i ∧ ∃ f, dst q = .jump i f ∧
      ∀ t, bank (f t) = (bank t).set j.val b
  | .Consume i => owner i = i ∧ WalkBytes.Lookup owner dst q (some i)
  | .Split i j => owner i = i ∧ owner j = j ∧ dst q = .fork i j
  | .Union alts => (∀ i ∈ alts.val, owner i = i) ∧ ∃ aux, Fan dst q aux alts.val ∧
      (∀ i ∈ aux, owner i = q) ∧ (q::aux).Nodup

variable [DecidableEq I] {owner dst bank b} {code : I → walk.Action I}

theorem simulate (matchOp : ∀ q, owner q = q → Instruction owner dst bank b q (code q))
    (seen : List I) (saved : Option B) (todo : List (Thread I B))
    {free left : List I} (a : Aligned owner free left)
    (roots : ∀ x ∈ todo, owner x.1 = x.1) :
    run code b free seen (saved.map bank) (todo.map (thread bank)) =
      Frontier.map bank (Stack.run dst left seen saved todo) := by
  cases todo with
  | nil => rw [Stack.run]; simp [WalkModel.run,Frontier.map]
  | cons hd rest =>
    obtain ⟨q,t⟩ := hd
    obtain ⟨root,tail⟩ := List.forall_mem_cons.mp roots
    change owner q = q at root
    rw [List.map_cons,thread,cons]
    by_cases mem : q ∈ free
    · have right := (a.roots q root).mpr mem
      have small : (free.erase q).length < free.length := by
        rw [List.length_erase_of_mem mem]
        have := List.length_pos_of_mem mem
        omega
      have next := a.erase root
      have op := matchOp q root
      rw [ite_eq_left mem]
      cases act : code q <;> rw [act] at op <;> simp only [Instruction] at op
      case Union alts =>
        obtain ⟨real,aux,fan,priv,unique⟩ := op
        obtain ⟨after,ok,eq⟩ := a.union root mem fan priv unique seen saved t rest
        rw [eq]
        have all : ∀ x ∈ alts.val.map (fun i => (i,t)) ++ rest, owner x.1 = x.1 := by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
            exact real i hi
          exact tail x h
        simpa [WalkModel.step,Function.comp_def,thread] using simulate matchOp seen saved _ ok all
      case Skip =>
        obtain ⟨_,ok,eq⟩ := WalkBytes.lookup op a root mem
        rw [eq]
        exact simulate matchOp seen saved rest ok tail
      case Consume i =>
        obtain ⟨_,ok,eq⟩ := WalkBytes.lookup op.2 a root mem
        rw [eq]
        by_cases used : i ∈ seen
        · simpa [WalkModel.step,WalkBytes.resume,used] using simulate matchOp seen saved rest ok tail
        · simp only [WalkModel.step,WalkBytes.resume,used,↓reduceIte]
          rw [simulate matchOp (i::seen) saved rest ok tail]
          rfl
      all_goals rw [Stack.run,dite_eq_left right]
      case Accept => rw [op]; rfl
      case Jump i =>
        rw [op.2]
        exact simulate matchOp seen saved ((i,t)::rest) next
          (List.forall_mem_cons.mpr ⟨op.1,tail⟩)
      case Write i j =>
        obtain ⟨real,f,eq,write⟩ := op
        rw [eq]
        simpa [thread,WalkModel.step,write] using simulate matchOp seen saved ((i,f t)::rest)
          next (List.forall_mem_cons.mpr ⟨real,tail⟩)
      case Split i j =>
        rw [op.2.2]
        exact simulate matchOp seen saved ((i,t)::(j,t)::rest) next
          (List.forall_mem_cons.mpr ⟨op.1,List.forall_mem_cons.mpr ⟨op.2.1,tail⟩⟩)
    · have absent := mt (a.roots q root).mp mem
      rw [ite_eq_right mem,List.erase_of_not_mem mem,Stack.run,dite_eq_right absent]
      exact simulate matchOp seen saved rest a tail
termination_by (free.length,todo.length)
decreasing_by
  all_goals first | apply Prod.Lex.left; exact small | apply Prod.Lex.right; simp_all only [List.length_cons,Nat.lt_succ_self]

#print axioms GateStudy.WalkLink.simulate
end GateStudy.WalkLink
