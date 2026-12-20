import Emit.LexProof

open Aeneas Aeneas.Std GateStudy.Contract.Literal GateStudy.ModuleProof
open GateStudy.TableText GateStudy.SourceProof GateStudy.PieceProof GateStudy.LexProof
open GateStudy.selectors.native
namespace GateStudy.TreeProof

mutual
def readBody : Nat → Reader Body
  | 0, _ => none
  | fuel+1, xs => do
    let (head,rest) ← readHead xs
    match head with
    | .done w => return (.done w,rest)
    | .jump i => return (.jump i,rest)
    | .table row => return (.table row,rest)
    | .branch w =>
      let (arms,tail) ← readCases fuel rest
      return (.branch w arms,tail)
def readCases : Nat → Reader Cases
  | 0, _ => none
  | fuel+1, xs => do
    let (keys,rest) ← tag fuel xs
    let (action,rest) ← readBody fuel rest
    match keys with
    | none =>
      let tail ← eat endBranch rest
      return (.fallback action,tail)
    | some ks =>
      let rest ← eat close rest
      let (arms,tail) ← readCases fuel rest
      return (.arm ks action arms,tail)
end

abbrev Writes (s : String) (f : Fragment) (out : String) :=
  write buffer s f = .ok out

theorem output {s out : String} {f : Fragment} (w : Writes s f out)
    (plain : ∀ ks, f ≠ .Arm ks) : out = s ++ PieceProof.literal f := by
  unfold Writes at w
  rw [fixed s f plain] at w
  simpa using w.symm

/- Each constructor records actual calls on a single threaded buffer.
    An arm's keys come from the inputs to the range writer. -/
mutual
inductive Block : String → Body → String → Prop where
  | done {s out w} (call : Writes s (.Return w) out) :
      Block s (.done (w.map UScalar.val)) out
  | table {s out row} (call : Writes s (.Delegate row) out) :
      Block s (.table row.val) out
  | jump {s out i} (call : Writes s (.Jump i) out) :
      Block s (.jump i.val) out
  | branch {s next out w arms} (call : Writes s (.Branch w) next)
      (entries : Matches next arms out) : Block s (.branch (w.map UScalar.val) arms) out
inductive Matches : String → Cases → String → Prop where
  | fallback {s next last out body} (start : Writes s .Default next)
      (action : Block next body last) (stop : Writes last .EndBranch out) :
      Matches s (.fallback body) out
  | arm {s next last more out keys body arms} (start : Writes s (.Arm keys) next)
      (ne : keys.val ≠ []) (bound : ∀ i ∈ keys.val, i.val < Usize.max)
      (action : Block next body last) (stop : Writes last .Close more)
      (rest : Matches more arms out) : Matches s (.arm (keys.val.map UScalar.val) body arms) out
end

def Consumed {α : Type} (read : Nat → Reader α) (s : String) (x : α) (out : String) :=
  ∃ text : String, out = s ++ text ∧ ∀ fuel, text.length ≤ fuel → ∀ tail,
    read fuel (text.toList ++ tail) = some (x,tail)

private theorem positive (h : Head) : 0 < (spell h).length := by
  have b : 0 < branch.length := by decide
  cases h <;> simp only [spell,String.length_append,show "return ".length = 7 from rfl,
    show "state = ".length = 8 from rfl,
    show delegate.length = 31 from rfl] <;> omega


theorem parsed {s out body} (h : Block s body out) : Consumed readBody s body out := by
  induction h using Block.rec (motive_2 := fun s x out _ => Consumed readCases s x out) with
  | @done s out w call =>
    refine ⟨spell (.done (w.map UScalar.val)),output call (by simp),?_⟩
    intro fuel bound tail
    have := positive (.done (w.map UScalar.val))
    cases fuel with
    | zero => omega
    | succ => simp only [readBody,head_ok,Option.bind_eq_bind,Option.bind_some,pure]
  | @table s out row call =>
    refine ⟨spell (.table row.val),output call (by simp),?_⟩
    intro fuel bound tail
    have := positive (.table row.val)
    cases fuel with
    | zero => omega
    | succ => simp only [readBody,head_ok,Option.bind_eq_bind,Option.bind_some,pure]
  | @jump s out i call =>
    refine ⟨spell (.jump i.val),output call (by simp),?_⟩
    intro fuel bound tail
    have := positive (.jump i.val)
    cases fuel with
    | zero => omega
    | succ => simp only [readBody,head_ok,Option.bind_eq_bind,Option.bind_some,pure]
  | @branch s next out w arms call entries ih =>
    obtain ⟨text,eq,parse⟩ := ih
    refine ⟨spell (.branch (w.map UScalar.val)) ++ text,?_,?_⟩
    · rw [eq,output call (by simp),String.append_assoc]; rfl
    intro fuel bound tail
    rw [String.length_append] at bound
    have := positive (.branch (w.map UScalar.val))
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [String.toList_append,List.append_assoc,readBody,head_ok,Option.bind_eq_bind,
        Option.bind_some,parse n (by omega),pure]
  | @fallback s next last out body start action stop ih =>
    obtain ⟨text,eq,parse⟩ := ih
    refine ⟨defaultArm ++ text ++ endBranch,?_,?_⟩
    · rw [output stop (by simp),eq,output start (by simp)]
      simp only [PieceProof.literal,String.append_assoc]
    intro fuel bound tail
    simp only [String.length_append,show defaultArm.length = 7 from rfl] at bound
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [String.toList_append,List.append_assoc,readCases,fallback_ok,Option.bind_eq_bind,
        Option.bind_some,parse n (by omega),eat_ok,pure]
  | @arm s next last more out keys body arms start ne limit action stop rest left right =>
    obtain ⟨ps,w,valid,well,labels⟩ := PieceProof.arm s keys ne limit
    obtain ⟨x,ex,px⟩ := left
    obtain ⟨y,ey,py⟩ := right
    unfold Writes at start
    rw [start] at w
    have eq : next = s ++ RangeProof.spell ps ++ arrow := by simpa using w
    refine ⟨RangeProof.spell ps ++ arrow ++ x ++ close ++ y,?_,?_⟩
    · rw [ey,output stop (by simp),ex,eq]
      simp only [PieceProof.literal,String.append_assoc]
    intro fuel bound tail
    simp only [String.length_append,show arrow.length = 6 from rfl] at bound
    have := NativeProof.pieces ps
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [String.toList_append,List.append_assoc,readCases,keys_ok ps well valid n (by omega),
        labels,Option.bind_eq_bind,Option.bind_some,px n (by omega),eat_ok,py n (by omega),pure]

end GateStudy.TreeProof
#print axioms GateStudy.TreeProof.parsed
