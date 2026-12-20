import Frontend.IndexProof
import Frontend.LanguageProof

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.Spec.Routing
open GateStudy.TDFA GateStudy.TDFA.Wiring GateStudy.AllocationProof
open GateStudy.EmissionProof GateStudy.IndexProof
open GateStudy.NumberedProof (Body anyByte)

namespace GateStudy.HostProof

/-- Each transition extends the predicate index at the front. The
    adjacency rows may gain branches but old entries keep all inputs. -/
structure Extension (g : Adj) (xs : Index) (h : Adj) (ys : Index) : Prop where
  done : Built h ys
  graph : Extends g h
  retained : ∀ item ∈ xs, item ∈ ys

variable {g h t u : Adj} {xs ys zs : Index} {a v : Usize}
    {key : Path.Bytes} {body : Body}

theorem Extension.refl (done : Built g xs) : Extension g xs g xs :=
  ⟨done,⟨Nat.le_refl _,fun _ _ _ _ => Iff.rfl⟩,fun _ h => h⟩

theorem Extension.follow (l : Extension g xs h ys) (r : Extension h ys t zs) :
    Extension g xs t zs :=
  ⟨r.done,l.graph.trans r.graph,fun item mem => r.retained _ (l.retained item mem)⟩

inductive PredicateCall : Adj → Usize → Body → Adj → Prop where
  | add {s m n t : Adj} {v : Usize} {e : Body} :
      Fresh s v m → Emit m 0#usize v e n → Insert n v anyByte v t → PredicateCall s v e t

theorem PredicateCall.grow (call : PredicateCall g v body h) (prev : Built g xs) :
    Extension g xs h ((v.val,body)::xs) := by
  cases call with
  | add node run last =>
    exact ⟨prev.add node run last,regular prev node run last,
      fun _ h => List.mem_cons_of_mem _ h⟩

/-- A literal path reaches a cached or freshly constructed trie prefix,
    then allocates a terminal with a loop and its finishing edges. -/
inductive LiteralCall : Adj → Path.Bytes → Bool → Usize → Adj → Prop where
  | finish {s m t : Adj} {a v : Usize} {key : Path.Bytes} {ext e extra} :
      Chain s key a → Fresh s v m →
      closure.literal_edges ext (decide (key.getLast? = some 47)) = .ok (e,extra) →
      Incoming v m (output a v e extra) t → LiteralCall s key ext v t

theorem LiteralCall.grow {ext} (call : LiteralCall g key ext v h) (prev : Built g xs) :
    Extension g xs h xs ∧ ∀ t, Extends h t →
      Nonempty (LiteralProof.Terminal t.slice key ext v) := by
  cases call with
  | finish chain node edge writes =>
    have add := trie prev node writes
    exact ⟨⟨prev.trie node writes,add.extendsGraph,fun _ h => h⟩,
      fun _ later => terminal chain edge add later⟩

/-- Extra trie prefixes constructed before reaching the location.
    A lookup hit requires no allocation. -/
inductive Grow : Adj → Adj → Prop where
  | refl {s : Adj} : Grow s s
  | step {s m u t : Adj} {v : Usize} {es} :
      Grow s m → Fresh m v u → Incoming v u es t → Grow s t

theorem Grow.extend (calls : Grow g h) (prev : Built g xs) :
    Extension g xs h xs := by
  induction calls with
  | refl => exact .refl prev
  | step _ fresh writes ih =>
    exact ih.follow ⟨ih.done.trie fresh writes,(trie ih.done fresh writes).extendsGraph,
      fun _ h => h⟩

inductive MainCall : Adj → Matcher → Usize → Adj → Prop where
  | exact {s m t : Adj} {v : Usize} {k : String} :
      Grow s m → LiteralCall m (Path.literal k) false v t → MainCall s (.exact k) v t
  | segment {s m t : Adj} {v : Usize} {k : String} :
      Grow s m → LiteralCall m (Path.literal k) true v t → MainCall s (.prefixPath k) v t
  | pattern {s t : Adj} {v : Usize} {e capture : Body} {r d base gs} :
      PredicateCall s v e t → NumberedProof.Layout r capture d base →
      AlgebraProof.Equivalent capture e → MainCall s (.pattern r gs) v t
  | direct {s t : Adj} {v : Usize} {e : Body} {r gs} :
      PredicateCall s v e t →
      (∀ p : TrieProof.Path128, (Regex.search r (TrieProof.bytes p)).isSome = true ↔
        Predicate.Search (EdgeProof.label p anyByte)
          (Thompson.meaning (Wiring.interpret (EdgeProof.label p) e)) [] p) →
      MainCall s (.pattern r gs) v t

theorem MainCall.grow {m} (call : MainCall g m v h) (prev : Built g xs) :
    ∃ ys, Extension g xs h ys ∧ ∀ t zs, Extension h ys t zs →
      LanguageProof.Main t.slice v m := by
  cases call with
  | exact more literal | segment more literal =>
    have first := more.extend prev
    obtain ⟨next,recognize⟩ := literal.grow first.done
    exact ⟨_,first.follow next,fun _ _ later => recognize _ later.graph⟩
  | pattern pred program laws =>
    exact ⟨_,pred.grow prev,fun _ _ later =>
      LanguageProof.pattern later.done (later.retained _ List.mem_cons_self) program laws⟩
  | direct pred equiv =>
    exact ⟨_,pred.grow prev,fun _ _ later =>
      LanguageProof.patternDirect later.done (later.retained _ List.mem_cons_self) equiv⟩

inductive Exclusions : Adj → List String → List Usize → Adj → Prop where
  | nil {s : Adj} : Exclusions s [] [] s
  | cons {s m t : Adj} {v : Usize} {e literal : Body} {k ks vs} :
      PredicateCall s v e m → PrefixProof.Word literal (Path.literal k) →
      AlgebraProof.Equivalent (PrefixProof.anchored literal) e →
      Exclusions m ks vs t → Exclusions s (k::ks) (v::vs) t

theorem Exclusions.grow {ks vs} (calls : Exclusions g ks vs h) (prev : Built g xs) :
    ∃ ys, Extension g xs h ys ∧ ∀ t zs, Extension h ys t zs →
      List.Forall₂ (fun k v => LanguageProof.Excluded t.slice (Path.literal k) v) ks vs := by
  induction calls generalizing xs with
  | nil => exact ⟨_,.refl prev,fun _ _ _ => .nil⟩
  | cons pred word same _ ih =>
    have first := pred.grow prev
    obtain ⟨_,rest,tail⟩ := ih first.done
    refine ⟨_,first.follow rest,fun _ _ later => .cons (.inr ?_) (tail _ _ later)⟩
    exact PrefixProof.exclusion later.done ((rest.follow later).retained _ List.mem_cons_self)
      word same

variable {n : Nat} {rules : Rules n} {row : Fin n → priority.Predicate}
    {ids : List (Fin n)}

inductive Compile (rules : Rules n) (row : Fin n → priority.Predicate) :
    Adj → List (Fin n) → Adj → Prop where
  | nil {s : Adj} : Compile rules row s [] s
  | cons {s m t u : Adj} {i is} :
      MainCall s (rules i).matcher (row i).accept m →
      Exclusions m (rules i).exclude (row i).exclusions.val t →
      Compile rules row t is u → Compile rules row s (i::is) u

theorem Compile.layouts (calls : Compile rules row g ids h) (prev : Built g xs) :
    ∃ ys, Extension g xs h ys ∧
      ∀ i ∈ ids, LanguageProof.RuleLayout h.slice (row i) (rules i) := by
  induction calls generalizing xs with
  | nil => exact ⟨_,.refl prev,by simp⟩
  | cons main exclude _ ih =>
    obtain ⟨_,one,language⟩ := main.grow prev
    obtain ⟨_,two,markers⟩ := exclude.grow one.done
    obtain ⟨_,rest,tail⟩ := ih two.done
    refine ⟨_,one.follow (two.follow rest),?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨language _ _ (two.follow rest),markers _ _ rest⟩
    · exact tail _ later

theorem host {r : alloc.vec.Vec ClosureProof.Arc} (one : g.val = [r]) (loop : r.val = [(anyByte,0#usize)])
    (calls : Compile rules row g ids h) (covers : ∀ i, i ∈ ids) (i : Fin n) :
    LanguageProof.RuleLayout h.slice (row i) (rules i) := by
  obtain ⟨_,_,layouts⟩ := calls.layouts (root one loop)
  exact layouts i (covers i)

#print axioms GateStudy.HostProof.host
end GateStudy.HostProof
