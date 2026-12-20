import Emit.PackedText
import Tagged.NativeProof

open GateStudy.TDFA GateStudy.Spec GateStudy.DispatchText GateStudy.HandoffProof
namespace GateStudy.BranchProof

/- A bare continue repeats the enclosing local byte decision after a
   parallel transfer. A labelled continue re-enters the dispatcher. -/
mutual
inductive Body where
  | done (r : Answer)
  | table (address : Nat)
  | jump (id : Nat)
  | again
  | test (loops : Bool) (eof : Answer) (arms : Cases)
inductive Cases where
  | fallback (ws : MovesProof.Writes) (body : Body)
  | arm (keys : List Nat) (ws : MovesProof.Writes) (body : Body) (rest : Cases)
end

def pick (b : Nat) : Cases → MovesProof.Writes × Body
  | .fallback ws body => (ws,body)
  | .arm keys ws body rest => if b ∈ keys then (ws,body) else pick b rest

structure Program where
  table : Option PackedProof.Table
  size : Nat
  labels : List (Nat × Body)
  entry : Body

def resolve (p : Program) : Body → Option Body
  | .jump i => p.labels.lookup i
  | body => some body

def advance (parent : Body) : Body → Body
  | .again => parent
  | body => body

def repeats : Body → Bool
  | .again => true
  | _ => false

def eval (p : Program) (body : Body) (bank : Bank) (pos : Nat) (path : Path.Bytes) :
    Option Output :=
  match resolve p body with
  | none | some .again | some (.jump _) => none
  | some (.table addr) => p.table.bind fun t => PackedProof.run t addr bank pos path
  | some (.done r) => some (finish (PackedText.row r) bank (pos + path.length))
  | some (.test loops r arms) =>
    match path with
    | [] => some (finish (PackedText.row r) bank pos)
    | b::bs =>
      let (ws,next) := pick b.toNat arms
      if !loops && (repeats next) then none
      else eval p (advance (.test loops r arms) next) (MovesProof.execute ws bank pos) (pos+1) bs

def exit (r : Row) : Answer := (r.winner,r.values)

theorem result (r : Row) (bank : Bank) (pos : Nat) :
    finish (PackedText.row (exit r)) bank pos = finish r bank pos := rfl

def writes : Command → MovesProof.Writes
  | .skip => []
  | .assign ws => ws

theorem transfer (c : Command) (bank : Bank) (pos : Nat) :
    MovesProof.execute (writes c) bank pos = applyCmd c bank pos := by cases c <;> rfl

variable {L : Type} {code : Code L} {t : PackedProof.Table}
    (a : NativeProof.Mixed code t) (p : Program) (link : Nat → L → Prop)

mutual
inductive Node : L → Body → Prop where
  | done {l} (native : a.table l = false) (last : code.terminal l = true) :
      Node l (.done (exit (code.exit l)))
  | table {l} (mode : a.table l = true) (found : p.table = some t) :
      Node l (.table (a.pack.address l))
  | test {l loops arms} (native : a.table l = false) (live : code.terminal l = false)
      (cases : Arms l loops (a.block l).fallback (a.block l).arms arms) :
      Node l (.test loops (exit (code.exit l)) arms)
inductive Target : L → Bool → L → Body → Prop where
  | again {parent loops} (enabled : loops = true) : Target parent loops parent .again
  | jump {parent loops id l} (known : link id l) : Target parent loops l (.jump id)
  | inline {parent loops l body} (bodyOk : Node l body) : Target parent loops l body
inductive Arms : L → Bool → L × Command →
    List (NativeProof.Arm L) → Cases → Prop where
  | other {parent loops body} {fallback : L × Command} (action : Target parent loops fallback.1 body) :
      Arms parent loops fallback [] (.fallback (writes fallback.2) body)
  | arm {parent loops fallback} {x : NativeProof.Arm L} {xs body rest}
      (action : Target parent loops x.action.1 body) (later : Arms parent loops fallback xs rest) :
      Arms parent loops fallback (x::xs) (.arm x.pattern (writes x.action.2) body rest)
end

def Labels : Prop :=
  ∀ id l, link id l → ∃ body, p.labels.lookup id = some body ∧ Node a p link l body

def Ready (l : L) (expr : Body) :=
  ∃ body, resolve p expr = some body ∧ Node a p link l body

variable {a p link} {l j : L} {loops : Bool} {expr parent : Body}

theorem picked {f : L × Command} {xs cases} (h : Arms a p link l loops f xs cases) (b : Nat) :
    (pick b cases).1 = writes (NativeProof.choose b f xs).2 ∧
    Target a p link l loops (NativeProof.choose b f xs).1 (pick b cases).2 := by
  induction xs generalizing cases with
  | nil =>
    cases h with
    | other action => exact ⟨rfl,action⟩
  | cons x xs ih =>
    cases h with
    | arm action later =>
      rw [NativeProof.choose,pick]
      by_cases matchKey : b ∈ x.pattern
      · simp only [matchKey,↓reduceIte]; exact ⟨trivial,action⟩
      · simp only [matchKey,↓reduceIte]; exact ih later

theorem resume (labels : Labels a p link) (current : Node a p link l parent)
    (move : Target a p link l loops j expr) :
    ((!loops && (repeats expr)) = false) ∧
      Ready a p link j (advance parent expr) := by
  cases move with
  | again enabled =>
    refine ⟨by simp [enabled],_,?_,current⟩
    cases current <;> rfl
  | jump known =>
    obtain ⟨next,hit,h⟩ := labels _ _ known
    exact ⟨by simp [repeats],_,hit,h⟩
  | inline h =>
    refine ⟨?_,_,?_,h⟩
    · cases h <;> simp [repeats]
    · cases h <;> rfl

theorem simulate (labels : Labels a p link) (ready : Ready a p link l expr)
    (bank : Bank) (pos : Nat) (path : Path.Bytes) :
    eval p expr bank pos path = NativeProof.run a l bank pos path := by
  induction path generalizing l expr pos bank with
  | nil =>
    obtain ⟨body,found,shape⟩ := ready
    cases shape with
    | done native last => simp [eval,found,NativeProof.run,native,result]
    | table mode t => simp [eval,found,NativeProof.run,mode,t]
    | test native live cases => simp [eval,found,NativeProof.run,native,result]
  | cons b bs ih =>
    obtain ⟨body,found,shape⟩ := ready
    cases shape with
    | done native last => simp [eval,found,NativeProof.run,native,last,result]
    | table mode t => simp [eval,found,NativeProof.run,mode,t]
    | @test l loops arms native live cases =>
      obtain ⟨same,move⟩ := picked cases b.toNat
      have current := Node.test native live cases
      obtain ⟨ok,next⟩ := resume labels current move
      rw [eval,found,NativeProof.run]
      simp only [native,live,Bool.false_eq_true,↓reduceIte]
      cases e : pick b.toNat arms with
      | mk ws dest =>
        rw [e] at same ok next
        dsimp only at same ok next
        simp only [same,ok,Bool.false_eq_true,↓reduceIte,transfer]
        exact ih next _ _

end GateStudy.BranchProof
#print axioms GateStudy.BranchProof.simulate
