import Frontend.RowProof

open Aeneas Aeneas.Std GateStudy.TableProof GateStudy.SubsetProof GateStudy.PruningProof
open GateStudy.ClassesProof
namespace GateStudy.InternProof

/-- Observable operations on the map and the append-only subset vector.
    The initial key has a separate flag even when its node list recurs.
    A map hit reuses the old ID. A miss assigns the pre-push length. -/
abbrev Key := Bool × List Usize
abbrev Index := Key → Option Nat

def put (m : Index) (k : Key) (i : Nat) : Index :=
  fun q => if q = k then some i else m q

inductive History (root : List Usize) : List (List Usize) → Index → List (List Usize × Nat) → Prop
  | init : History root [root] (put (fun _ => none) (true,root) 0) []
  | hit {xs m calls dst i} (prev : History root xs m calls)
      (found : m (false,dst) = some i) : History root xs m ((dst,i)::calls)
  | miss {xs m calls dst} (prev : History root xs m calls)
      (absent : m (false,dst) = none) :
      History root (xs ++ [dst]) (put m (false,dst) xs.length) ((dst,xs.length)::calls)

variable {root : List Usize} {xs : List (List Usize)} {m : Index}
  {calls : List (List Usize × Nat)}

structure Valid (root : List Usize) (xs : List (List Usize)) (m : Index)
    (calls : List (List Usize × Nat)) : Prop where
  initial : xs[0]? = some root
  live : ∀ k i, m k = some i → xs[i]? = some k.2 ∧ (k.1 = true ↔ i = 0)
  stable : ∀ p ∈ calls, m (false,p.1) = some p.2

theorem valid (log : History root xs m calls) : Valid root xs m calls := by
  induction log with
  | init =>
    constructor
    · rfl
    · intro k i read
      unfold put at read
      split at read
      · rename_i eq
        subst k
        obtain rfl := Option.some.inj read
        simp
      · contradiction
    · simp
  | hit _ found ih =>
    exact ⟨ih.initial,ih.live,by simp only [List.forall_mem_cons]; exact ⟨found,ih.stable⟩⟩
  | @miss xs m calls dst prev absent ih =>
    have pos : 0 < xs.length := (List.getElem?_eq_some_iff.mp ih.initial).choose
    constructor
    · rw [List.getElem?_append_left pos,ih.initial]
    · intro k i read
      unfold put at read
      split at read
      · rename_i eq
        subst k
        obtain rfl := Option.some.inj read
        simp [Nat.ne_of_gt pos]
      · obtain ⟨at_i,flag⟩ := ih.live k i read
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_i).choose]
        exact ⟨at_i,flag⟩
    · intro p mem
      rcases List.mem_cons.mp mem with rfl | old
      · simp [put]
      · have read := ih.stable p old
        unfold put
        split
        · rename_i eq
          rw [eq,absent] at read
          contradiction
        · exact read

theorem resolve (log : History root xs m calls) (dst : List Usize) (i : Nat)
    (used : (dst,i) ∈ calls) : xs[i]? = some dst ∧ i ≠ 0 := by
  have inv := valid log
  have result := inv.live _ _ (inv.stable _ used)
  simpa using result

variable {size : Nat} {g : ClosureProof.Graph} {view : View Usize} {t : Table size}

/-- Local calls of the subset builder before the lookup. Multiple
    columns may refer to one call via the byte-class representative. -/
structure Construction (g : ClosureProof.Graph) (view : View Usize) (t : Table size) where
  root : List Usize
  states : List (List Usize)
  index : Index
  calls : List (List Usize × Nat)
  log : History root states index calls
  zero : t.root.val = 0
  atStart : ∀ q, t.start q = decide (q.val = 0)
  read : ∀ q xs, states[q.val]? = some xs → t.active q = nodes xs
  initial : Nodes Usize
  close : CloseRun g true false (nodes [0#usize]) initial
  first : Cut view initial (nodes root)
  tests : List U128
  collected : ∀ m, m ∈ tests ↔ m ∈ masks g
  out : Fin size → Fin 128 → Nodes Usize
  dest : Fin size → Fin 128 → List Usize
  scan : ∀ q b, rep tests b = b → Direct g (mask b) (t.active q) (out q b)
  cut : ∀ q b, rep tests b = b → Cut view (out q b) (nodes (dest q b))
  columns : Slice Usize
  dictionary : RepresentativeProof.Dictionary
  entries : RepresentativeProof.History (signatures tests) columns.val dictionary
  rows : ∀ q, RowProof.Row columns (fun b => (t.next q b).val) fun i z =>
    ∀ b : Fin 128, i.val = b.val → rep tests b = b → (dest q b,z.val) ∈ calls

def Construction.init (c : Construction g view t) : Initial g view t where
  out := c.initial
  close := c.close
  cut := by
    have atRoot := (valid c.log).initial
    rw [c.read t.root c.root (by rw [c.zero]; exact atRoot)]
    exact c.first
  first := by simp [c.atStart,c.zero]

def Construction.cell (c : Construction g view t) (q : Fin size) (b : Fin 128) :
    Cell g view t q b := by
  let r := rep c.tests b
  have fixedPoint : rep c.tests r = r := fixed _ _
  have step : t.next q b = t.next q r := by
    rcases Nat.eq_or_lt_of_le (bound c.tests b) with eq | lt
    · rw [show r = b from Fin.ext eq]
    · exact Fin.ext ((c.rows q).copied c.entries b lt)
  have used : (c.dest q r,(t.next q r).val) ∈ c.calls := by
    obtain ⟨i,z,hi,hz,call⟩ := (c.rows q).used c.entries r fixedPoint
    rw [← hz]
    exact call r hi fixedPoint
  have result := resolve c.log _ _ used
  refine ⟨c.out q r,⟨c.tests,mask r,covered _ _ c.collected,?_,c.scan q r fixedPoint⟩,?_,?_⟩
  · rw [extracted,extracted,show signature c.tests (mask r) = _ from same c.tests b]
  · rw [step,c.read _ _ result.1]
    exact c.cut q r fixedPoint
  · rw [step,c.atStart]; exact decide_eq_false result.2

theorem Construction.walk (c : Construction g view t) (p : List (Fin 128)) :
    t.start (state t p) = p.isEmpty ∧ Run g view (p.map mask) (t.active (state t p)) :=
  TableProof.walk c.init c.cell p

#print axioms valid
#print axioms resolve
#print axioms Construction.walk
end GateStudy.InternProof
