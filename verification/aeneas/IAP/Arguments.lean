import IAP.ReaderProof
import IAP.EmitterProof
import Shared.PlanProof

open Aeneas Aeneas.Std generator GateStudy.Spec.IAP GateStudy.Contract
open GateStudy.Policy (Atom Expr)
open GateStudy.EmitterProof GateStudy.ReaderProof
namespace GateStudy.Arguments

def valid (a : Atom) : Prop := ∃ c : Call, atom c = a

def safe : Expr → Prop
  | .atom a => valid a
  | .both x y | .either x y => safe x ∧ safe y

variable {r : resolved.Client} {c : Client}

private theorem field (rep : ClientData r c) (key : String) (v : Str)
    {q : Expr} (ok : member c key (decode v) = some q) : safe q := by
  simp only [member] at ok
  split at ok
  · rename_i inside
    cases ok
    rw [← rep.fields,List.length_map] at inside
    have limit := r.fields.property
    let slot := Usize.ofNatCore (c.schema.keys.idxOf key) (by
      simp [Usize.max,Usize.numBits] at limit
      change c.schema.keys.idxOf key < 2 ^ System.Platform.numBits
      rw [← rep.fields]
      omega)
    exact ⟨.contains slot v,rfl⟩
  · contradiction

private theorem series (op : Bool) (x : Expr) (xs : List Expr)
    (each : ∀ j (h : j < (x::xs).length), safe (x::xs)[j]) :
    safe (EmitterProof.fold op x xs) := by
  induction xs generalizing x with
  | nil => exact each 0 (by simp)
  | cons y ys ih =>
    rw [EmitterProof.fold]
    have left : safe x := each 0 (by simp)
    have right := ih y (fun i h => each (i+1) (Nat.succ_lt_succ h))
    split <;> exact ⟨left,right⟩

theorem expression (client : ClientData r c) {e : input.Expr} {x : Allow} (rep : Encodes e x)
    {q : Expr} (resolved : resolve c x.named = some q) : safe q := by
  induction rep generalizing q with
  | group v =>
    simp only [Allow.named,resolve,Option.bind_eq_some_iff] at resolved
    obtain ⟨k,_,h⟩ := resolved
    exact field client k v h
  | claim k v =>
    simp only [Allow.named,resolve] at resolved
    split at resolved
    · cases resolved; exact ⟨.subject v,rfl⟩
    · exact field client _ v resolved
  | branch op cs x xs size _ ih =>
    rw [Allow.named] at resolved
    obtain ⟨a,others,pair,rfl⟩ := resolve_list c op x xs resolved
    apply series
    intro j h
    exact ih j (by rw [pair.length_eq];exact h) (pair.get (by rw [pair.length_eq]; exact h) h)


def typed (xs : Predicate.Code) := ∀ a, Predicate.Token.test a ∈ xs → valid a

theorem tokens {e : Expr} (ok : safe e) (parent : Option Bool) :
    typed (Predicate.emit parent e) := by
  induction e generalizing parent with
  | atom a =>
    intro b mem
    simp [Predicate.emit] at mem
    subst b
    exact ok
  | both x y ih jh | either x y ih jh =>
    intro a mem
    simp only [Predicate.emit,Predicate.wrap] at mem
    split at mem <;> simp at mem <;> exact mem.elim (ih ok.1 _ a) (jh ok.2 _ a)

variable {α : Type} {d : Input α}

private theorem arms (wf : NixValid d) {cs : Slice resolved.Client}
    (clients : List.Forall₂ ClientData cs.val d.clients)
    {i ps rs t} (data : Rows i ps rs) (links : List.Forall₂ (Linked wf) ps t) :
    ∀ arm ∈ Native.arms t i, typed (Predicate.emitCase arm).body := by
  induction data generalizing t with
  | nil => cases links; simp [Native.arms]
  | forward n _ ih =>
    cases links with
    | cons head tail =>
      obtain ⟨ok,rfl⟩ := head
      exact ih tail
  | oidc row id cond _ ih =>
    cases links with
    | cons head tail =>
      obtain ⟨ok,rfl⟩ := head
      have bound := List.idxOf_lt_length_iff.mpr ok.1
      let j : Fin d.clients.length :=
        ⟨d.providers.idxOf (decode row.provider),by simpa [Input.providers] using bound⟩
      let b := binding _ (wf.clients _ (d.clients.get_mem j)) _
        (ok.2 _ (d.clients.get_mem j) (provider_name _ ok.1))
      have hi : j.val < cs.val.length := by rw [clients.length_eq]; exact j.isLt
      have client : ClientData cs.val[j.val] (d.clients.get j) := clients.get hi j.isLt
      have safeBody {x : Condition Allow} (data : ConditionData row.condition x)
          {q : Condition Expr} (h : lower (d.clients.get j) (named x) = some q) :
          typed (Predicate.emitCase ⟨i,j.val,q⟩).body := by
        generalize row.condition = raw at data
        cases data with
        | login => cases h; simp [typed,Predicate.emitCase]
        | require rep =>
          simp only [named,lower,Option.map_eq_some_iff] at h
          obtain ⟨e,eq,rfl⟩ := h
          exact tokens (expression client rep eq) none
      intro a mem
      rcases List.mem_cons.mp mem with eq|later
      · subst a
        exact safeBody cond b.linked
      · exact ih tail _ later

theorem generated {Config Program : Type} {project : Config → Input α}
    {env : Environment Config Program} {config : Config} {files : Files} {program : Program}
    (accepted : RustAccepted project (build project env) config files program) :
    ∀ row ∈ Predicate.code accepted.nix, typed row.body := by
  have ok := accepted.generated
  cases raw : Marshal.prepare (project config) with
  | none => cases h : env.other config <;> simp [build,h,raw] at ok
  | some args =>
    intro row mem
    obtain ⟨a,hit,rfl⟩ := List.mem_map.mp mem
    exact arms accepted.nix args.data.clients args.data.inputs (linked_all accepted.nix) a hit

end GateStudy.Arguments
#print axioms GateStudy.Arguments.expression
#print axioms GateStudy.Arguments.tokens
#print axioms GateStudy.Arguments.generated
