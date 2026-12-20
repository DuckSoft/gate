import Emit.FrameProof

open Aeneas Aeneas.Std Aeneas.Std.WP
open GateStudy.HandoffProof GateStudy.BranchProof GateStudy.FrameProof
open GateStudy.TagTree GateStudy.RenderProof GateStudy.DispatchText
namespace GateStudy.TagCalls

/-- The logical command and the two printed tuples come from the same
    transfer. Empty assignments, including the identity, emit nothing. -/
inductive Parallel : String → Command → String → Prop where
  | lower {op ws lhs rhs} (src : String)
      (logical : moves.lower MovesProof.traceWrites op [] = .ok ws)
      (actual : moves.lower sink op ("","") = .ok (lhs,rhs)) :
      Parallel src (.assign ws) (src ++ AssignProof.statement lhs rhs)
  | empty {op lhs rhs} (src : String) (identity : moves.identity op = .ok true)
      (actual : moves.lower sink op ("","") = .ok (lhs,rhs)) :
      Parallel src .skip (src ++ AssignProof.statement lhs rhs)

private theorem sparse_empty (op : Slice moves.Source) (identity : moves.identity op = .ok true) :
    MovesProof.sparse 0 (op.val.map MovesProof.decode) = [] := by
  have item := IdentityProof.same op 0#usize op.val (by simp) identity
  suffices ∀ (xs : List TDFA.Source) (j : Nat),
      (∀ (i : Nat) (x : TDFA.Source), xs[i]? = some x → x = .old (j+i)) → MovesProof.sparse j xs = [] by
    exact this _ 0 (by simpa using item)
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons v vs ih =>
    intro j all
    have head := all 0 v rfl
    have rest := ih (j+1) (by
      intro i x h
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact all (i+1) x h)
    simp [MovesProof.sparse,head,rest]

theorem transfer {src c out} (h : Parallel src c out) : out = src ++ emit (writes c) := by
  cases h with
  | @lower op ws lhs rhs src logical actual =>
    have fact := MovesProof.loop_correct MovesProof.traceWrites id (by intros; rfl)
      op [] 0#usize op.val (by simp)
    change spec (moves.lower MovesProof.traceWrites op []) (fun result =>
      result = [] ++ MovesProof.sparse 0 (op.val.map MovesProof.decode)) at fact
    have printed := tuple_correct op
    rw [logical,spec_ok] at fact
    rw [actual,spec_ok] at printed
    simp only [List.nil_append] at fact
    rw [← fact] at printed
    simp only [emit,writes,← printed]
  | @empty op lhs rhs src identity actual =>
    have printed := tuple_correct op
    rw [actual,spec_ok,sparse_empty op identity] at printed
    simp only [emit,writes,← printed]

variable {L : Type} {code : Code L} {t : PackedProof.Table}
    (a : NativeProof.Mixed code t) (table : Option PackedProof.Table) (link : Nat → L → Prop)

/- Trace of successful writer calls in a recursive block. The body
    and parsed cases are outputs of the proof below. -/
mutual
inductive Block : L → String → String → Prop where
  | done {l r src out} (native : a.table l = false) (terminal : code.terminal l = true)
      (answer : decoded r = exit (code.exit l)) (call : Writes src (.Return r) out) :
      Block l src out
  | tableCall {l src out} {addr : Usize} (mode : a.table l = true) (loaded : table = some t)
      (address : addr.val = a.pack.address l) (call : Writes src (.Delegate addr) out) :
      Block l src out
  | test {l r loops src u v out} (native : a.table l = false) (live : code.terminal l = false)
      (answer : decoded r = exit (code.exit l)) (call : Writes src (.Test loops r) u)
      (branches : Branches l loops (a.block l).fallback (a.block l).arms u v)
      (stop : if loops then Writes v .Close out else out = v) :
      Block l src out
inductive Action : L → Bool → L → String → String → Prop where
  | again {parent loops src out} (enabled : loops = true) (call : Writes src .Again out) :
      Action parent loops parent src out
  | jump {parent loops dest src out} {id : Usize} (known : link id.val dest) (call : Writes src (.Jump id) out) :
      Action parent loops dest src out
  | inline {parent loops dest src out} (body : Block dest src out) : Action parent loops dest src out
inductive Branches : L → Bool → L × Command → List (NativeProof.Arm L) → String → String → Prop where
  | other {parent loops src u v w x out} {f : L × Command}
      (beginCall : Writes src .Default u) (assign : Parallel u f.2 v)
      (action : Action parent loops f.1 v w) (stop : Writes w .Close x) (last : Writes x .Close out) :
      Branches parent loops f [] src out
  | arm {parent loops f arms u v w x out} (first : NativeProof.Arm L)
      (start : Writes (first.before ++ first.text) .Arm u) (assign : Parallel u first.action.2 v)
      (action : Action parent loops first.action.1 v w) (stop : Writes w .Close x)
      (later : Branches parent loops f arms x out) :
      Branches parent loops f (first::arms) first.before out
end

variable {a table link}

theorem block {l : L} {src out : String} (calls : Block a table link l src out) :
    ∃ body text, out = src ++ text ∧ Printed body text ∧
      ∀ p : Program, p.table = table → Node a p link l body := by
  induction calls using Block.rec
    (motive_2 := fun parent loops dest src out _ =>
      ∃ body text, out = src ++ text ∧ Printed body text ∧
        ∀ p : Program, p.table = table → Target a p link parent loops dest body)
    (motive_3 := fun parent loops f xs src out _ =>
      ∃ cases text, out = src ++ text ∧ Entries cases text ∧
        ∀ p : Program, p.table = table → Arms a p link parent loops f xs cases) with
  | done native terminal answer call =>
    refine ⟨_,_,exactText call,.done call.1,?_⟩
    intro p _
    rw [answer]
    exact .done native terminal
  | tableCall mode loaded address call =>
    refine ⟨_,_,exactText call,.delegate _,?_⟩
    intro p same
    rw [address]
    exact .table mode (same.trans loaded)
  | @test l r loops src u v out native live answer call branches stop ih =>
    obtain ⟨cs,txt,eq,entries,h⟩ := ih
    refine ⟨_,_,?_,.test (loops := loops) call.1 entries,?_⟩
    · split at stop
      · rw [exactText stop,eq,exactText call]
        simp_all only [syntaxOf,endLoop,↓reduceIte,close,String.append_assoc]
      · rw [stop,eq,exactText call]
        simp_all only [syntaxOf,endLoop,Bool.false_eq_true,↓reduceIte,String.append_assoc,String.append_empty]
    · intro p same
      rw [answer]
      exact .test native live (h p same)
  | again enabled call =>
    exact ⟨_,_,exactText call,.again,fun _ _ => .again enabled⟩
  | jump known call =>
    exact ⟨_,_,exactText call,.jump _,fun _ _ => .jump known⟩
  | inline _ ih =>
    obtain ⟨body,text,eq,printed,h⟩ := ih
    exact ⟨_,_,eq,printed,fun p same => .inline (h p same)⟩
  | other beginCall assign action stop last ih =>
    obtain ⟨b,text,eq,printed,h⟩ := ih
    refine ⟨_,_,?_,.other _ printed,fun p same => .other (h p same)⟩
    rw [exactText last,exactText stop,eq,transfer assign,exactText beginCall]
    simp [syntaxOf,close,closeCases,String.append_assoc]
  | arm x start assign action stop later ih tail =>
    obtain ⟨b,text,eq,printed,h⟩ := ih
    obtain ⟨cs,rest,eq',entries,k⟩ := tail
    obtain ⟨ps,run,well,_,keys⟩ := RangeProof.ranges_correct x.keys x.before x.bounded
    rw [x.emitted] at run
    have spell : x.text = RangeProof.spell ps := by simpa using run
    have ne : ps ≠ [] := by intro e; simp [e,x.nonempty] at keys
    refine ⟨_,_,?_,.arm ps well ne (writes x.action.2) printed entries,?_⟩
    · rw [eq',exactText stop,eq,transfer assign,exactText start,spell]
      simp [syntaxOf,String.append_assoc]
    · intro p same
      rw [show ps.flatMap RangeProof.interval = x.pattern from keys.trans x.expand.symm]
      exact .arm (h p same) (k p same)

end GateStudy.TagCalls
#print axioms GateStudy.TagCalls.transfer
#print axioms GateStudy.TagCalls.block
