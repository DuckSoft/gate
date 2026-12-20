import Frontend.AllocationProof
import Frontend.RepeatProof
import Frontend.AlgebraProof

open Aeneas Aeneas.Std GateStudy.TDFA GateStudy.TDFA.Thompson GateStudy.TDFA.Wiring
open GateStudy.AllocationProof
open GateStudy.NumberedProof (Body anyByte)

namespace GateStudy.EmissionProof

/-- Only the adjacency component of a successful node operation matters
    for recognition. Owner labels are handled separately by pruning. -/
def Fresh (g : Adj) (v : Usize) (g' : Adj) :=
  ∃ (T : Type) (os os' : alloc.vec.Vec T) (o : T),
    closure.new_node g os o = .ok (v,g',os')

def Insert (g : Adj) (a : Usize) (e : closure.Edge) (b : Usize) (g' : Adj) :=
  closure.insert g.slice a e b = .ok g'.slice

variable {g g' : Adj} {a b : Usize} {n : Nat} {es : Edges closure.Edge}

theorem Fresh.next (call : Fresh g a g') (init : View g.slice n es) :
    a.val = n ∧ View g'.slice (n+1) es := by
  obtain ⟨T,os,os',o,add⟩ := call
  obtain ⟨id,v,_⟩ := fresh init add
  exact ⟨id,v⟩

/-- Calls made by the repetition adapter. The only recursive assumption
    is the compilation contract for its strictly smaller child. -/
structure Calls {B H E : Type} (sink : thompson.Builder B H E)
    (rows : B → Adj) (expr : H) (body : Body) : Prop where
  node : ∀ {s t c}, sink.SinkInst.fresh s = .ok (.Ok c,t) → Fresh (rows s) c (rows t)
  epsilon : ∀ {s t a b}, sink.SinkInst.epsilon s a b = .ok (.Ok (),t) →
    Insert (rows s) a .Always b (rows t)
  child : ∀ {s t n es a b}, View (rows s).slice n es → a.val < n → b.val < n →
    sink.body s expr a b = .ok (.Ok (),t) →
    View (rows t).slice (n+count body) (es ++ edges .Always body a.val b.val n)

theorem Calls.builder {B H E : Type} {sink : thompson.Builder B H E}
    {rows : B → Adj} {expr : H} {body : Body} (calls : Calls sink rows expr body) :
    RepeatProof.Builder sink expr .Always body (fun s => View (rows s).slice) :=
  ⟨fun init run => (calls.node run).next init,
   fun init _ _ run => insert init (calls.epsilon run),calls.child⟩

/-- Local call trace, indexed by the normalized recognition expression.
    Concatenation allocates its intermediate node before the first child.
    Alternatives share endpoints and are emitted consecutively. -/
inductive Emit : Adj → Usize → Usize → Body → Adj → Prop where
  | atom {s t a b e} : Insert s a e b t → Emit s a b (.atom e) t
  | choices {s m t a b x y} : Emit s a b x m → Emit m a b y t →
      Emit s a b (.orElse x y) t
  | sequence {s s' m t a b c x y} : Fresh s c s' →
      Emit s' a c x m → Emit m c b y t → Emit s a b (.concat x y) t
  | counted {B H E : Type} {sink : thompson.Builder B H E}
      {rows : B → Adj} {expr : H} {body : Body} {s t a b lo hi} :
      Calls sink rows expr body → lo.val ≤ (hi.getD lo).val →
      thompson.«repeat» sink s expr a b lo hi = .ok (.Ok (),t) →
      Emit (rows s) a b (Repeat.lower .Always body lo.val (hi.map UScalar.val)) (rows t)

theorem Emit.wiring {body : Body} (run : Emit g a b body g')
    (init : View g.slice n es) (ha : a.val < n) (hb : b.val < n) :
    View g'.slice (n+count body) (es ++ edges .Always body a.val b.val n) := by
  induction run generalizing n es with
  | atom call => exact insert init call
  | choices _ _ il ir =>
    have left := il init ha hb
    have right := ir left (by omega) (by omega)
    simpa only [count,edges,Nat.add_assoc,List.append_assoc] using right
  | sequence call _ _ il ir =>
    obtain ⟨eq,next⟩ := call.next init
    have left := il next (by omega) (by omega)
    have right := ir left (by omega) (by omega)
    simpa only [count,edges,eq,Nat.add_assoc,List.append_assoc] using right
  | counted calls valid run =>
    exact RepeatProof.emitted calls.builder valid init ha hb run

abbrev Index := List (Nat × Body)

def Built (g : Adj) (xs : Index) :=
  ∃ n es, View g.slice n es ∧ Batch.Built .Always anyByte n es xs

variable {xs : Index} {v : Usize} {body : Body}
theorem root {row : alloc.vec.Vec GateStudy.ClosureProof.Arc}
    (one : g.val = [row]) (loop : row.val = [(anyByte,0#usize)]) :
    Built g [] := by
  refine ⟨1,[(0,anyByte,0)],⟨?_,?_⟩,.root⟩
  · change g.val.length = 1
    simp [one]
  rintro ⟨i,f,j⟩
  have one' : g.slice.val = [row] := one
  constructor
  · rintro ⟨u,v,rfl,rfl,r,atRow,mem⟩
    have small := (List.getElem?_eq_some_iff.mp atRow).choose
    simp [one'] at small
    have eq : u.val = 0 := by omega
    simp [one',eq] at atRow
    subst r
    simp [loop] at mem
    obtain ⟨rfl,rfl⟩ := mem
    simp [eq]
  · intro mem
    simp at mem
    obtain ⟨rfl,rfl,rfl⟩ := mem
    exact ⟨0#usize,0#usize,by simp,by simp,row,by simp [one'],by simp [loop]⟩

/-- Allocating a trie node does not affect previous predicates. This
    includes an optional terminal loop and multiple incoming edges. -/
inductive Incoming (v : Usize) : Adj → Edges closure.Edge → Adj → Prop where
  | nil {s} : Incoming v s [] s
  | cons {s t u a e es} : Insert s a e v t → Incoming v t es u →
      Incoming v s ((a.val,e,v.val)::es) u

theorem Incoming.append {extra} (writes : Incoming v g extra g')
    (view : View g.slice n es) :
    View g'.slice n (es ++ extra) ∧ ∀ e ∈ extra, e.2.2 = v.val := by
  induction writes generalizing es with
  | nil => simp [view]
  | cons call _ ih =>
    obtain ⟨next,targets⟩ := ih (insert view call)
    refine ⟨by simpa using next,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl|h
    · rfl
    · exact targets _ h

theorem Built.trie {s : Adj} {extra} (prev : Built g xs)
    (node : Fresh g v s) (writes : Incoming v s extra g') : Built g' xs := by
  obtain ⟨k,old,view,built⟩ := prev
  obtain ⟨eq,next⟩ := node.next view
  obtain ⟨final,targets⟩ := writes.append next
  exact ⟨_,_,final,.extend built (by omega) fun e h => by rw [targets e h,eq]; omega⟩


/-- Compile one predicate. Its ID is the terminal allocated before the
    body, and the last edge keeps a successful match alive until EOF. -/
theorem Built.add {s t : Adj} (prev : Built g xs) (node : Fresh g v s)
    (run : Emit s 0#usize v body t) (last : Insert t v anyByte v g') :
    Built g' ((v.val,body)::xs) := by
  obtain ⟨k,old,view,built⟩ := prev
  obtain ⟨eq,init⟩ := node.next view
  have wired := run.wiring init (by simp) (by omega)
  have final := insert wired last
  subst k
  exact ⟨_,_,by simpa [Batch.chunk,List.append_assoc] using final,Batch.Built.add body built⟩

theorem Built.pattern {r : GateStudy.Spec.Regex.Program} {capture : Body} {d base : Nat}
    (done : Built g xs) (mem : (v.val,body) ∈ xs)
    (program : NumberedProof.Layout r capture d base)
    (laws : AlgebraProof.Equivalent capture body) (p : GateStudy.TrieProof.Path128) :
    (GateStudy.Spec.Regex.search r (GateStudy.TrieProof.bytes p)).isSome = true ↔
      GateStudy.TrieProof.finalAt g.slice p v := by
  obtain ⟨_,_,view,built⟩ := done
  exact AlgebraProof.accepts ⟨body,capture,_,_,_,layout view built mem,program,laws⟩ p

#print axioms GateStudy.EmissionProof.root
#print axioms GateStudy.EmissionProof.Built.trie
#print axioms GateStudy.EmissionProof.Emit.wiring
#print axioms GateStudy.EmissionProof.Built.add
#print axioms GateStudy.EmissionProof.Built.pattern
end GateStudy.EmissionProof
