import IAP.Invoke

open Aeneas Aeneas.Std GateStudy.ReaderProof GateStudy.EmitterProof
open GateStudy.Contract GateStudy.Contract.Predicate
namespace GateStudy.Runtime

/-- Interpret control tokens directly. Only a test whose operand is
    required can issue a call to the extracted Snapshot implementation. -/
def evaluate (s : reader.Snapshot) (st : State) : Code → Result (State × List Policy.Atom)
  | [] => .ok (st,[])
  | t::ts =>
    match st with
    | none => .ok (none,[])
    | some (f,stack) =>
      match t with
      | .test a =>
        if skip f stack then evaluate s ((feed f false).bind (fun x => some (x,stack))) ts
        else do
          let call ← Invoke.arguments a
          let v ← invoke s call
          let (out,rest) ← evaluate s ((feed f v).bind (fun x => some (x,stack))) ts
          Result.ok (out,atom call::rest)
      | .yes => evaluate s ((feed f true).bind (fun x => some (x,stack))) ts
      | .left => evaluate s (some (.start,f::stack)) ts
      | .right =>
        match f,stack with
        | .value b,g::gs => evaluate s ((feed g b).bind (fun x => some (x,gs))) ts
        | _,_ => .ok (none,[])
      | .op op =>
        match f with
        | .value b => evaluate s (some (.pending op b,stack)) ts
        | _ => .ok (none,[])

private theorem failed (s : Policy.Snapshot) (xs : Code) :
    xs.foldl (Predicate.step s) none = none ∧ trace s none xs = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih => exact ih

theorem tokens (s : reader.Snapshot) (st : State) {xs : Code} (args : Arguments.typed xs) :
    evaluate s st xs = .ok (xs.foldl (Predicate.step (project s)) st,trace (project s) st xs) := by
  induction xs generalizing st with
  | nil => rfl
  | cons t ts ih =>
    have go := fun st => ih st (fun a h => args a (List.mem_cons_of_mem t h))
    cases st with
    | none =>
      obtain ⟨out,calls⟩ := failed (project s) (t::ts)
      rw [out,calls]
      rfl
    | some fs =>
      obtain ⟨f,stack⟩ := fs
      rw [List.foldl_cons]
      cases t <;> rw [trace]
      case test a =>
        obtain ⟨c,ok,decode,hit⟩ := Invoke.read s (args a List.mem_cons_self)
        rw [evaluate]
        cases h : skip f stack <;>
          simp only [Predicate.step,h,Bool.false_eq_true,↓reduceIte,ok,bind_ok,hit,go,decode,
            Option.bind_eq_bind,Option.bind_some,pure]
        rfl
      case yes =>
        rw [evaluate,go]
        cases f <;> rfl
      case left => exact go _
      case right =>
        cases f <;> cases stack <;>
          simp [evaluate,Predicate.step,go,(failed (project s) ts).1,(failed (project s) ts).2]
      case op op =>
        cases f <;>
          simp [evaluate,Predicate.step,go,(failed (project s) ts).1,(failed (project s) ts).2]

      all_goals simp

def body (s : reader.Snapshot) (xs : Code) : Result (Option Bool × List Policy.Atom) := do
  let (out,reads) ← evaluate s (some (.start,[])) xs
  match out with
  | some (.value b,[]) => Result.ok (some b,reads)
  | _ => Result.ok (none,reads)

def run (file : ByteArray) (id client : Usize) (s : reader.Snapshot) :=
  match Parse.parse file with
  | none => Result.ok (none,[])
  | some cases => dispatchCase id.val client.val (.ok (some false,[])) (body s) cases

theorem dispatch (s : reader.Snapshot) (id client : Nat) (cs : List Case)
    (typed : ∀ c ∈ cs, Arguments.typed c.body) :
    dispatchCase id client (.ok (some false,[])) (body s) cs =
      .ok (Predicate.run id client (project s) cs,calls id client (project s) cs) := by
  unfold Predicate.run calls
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [dispatchCase]
    split
    · have program := tokens s (some (.start,[])) (typed c List.mem_cons_self)
      simp only [body,program,bind_ok,execute]
      generalize c.body.foldl (Predicate.step (project s)) (some (.start,[])) = out
      cases out with
      | none => rfl
      | some p => obtain ⟨f,stack⟩ := p; cases f <;> cases stack <;> rfl
    · exact ih (fun x h => typed x (List.mem_cons_of_mem _ h))

variable {α Config Program : Type} {proj : Config → Input α}
  {env : Environment Config Program} {config : Config} {files : Files} {program : Program}

theorem accepted (h : RustAccepted proj (build proj env) config files program)
    (id client : Usize) (s : reader.Snapshot) :
    run files.policies id client s =
      .ok (some (Native.run id.val client.val (project s) (generate h.nix)),
        observed (project s) client.val (Native.lookup (table h.nix) id.val)) := by
  obtain ⟨printed,output⟩ := accepted_source h
  rw [run,printed,Parse.roundtrip]
  exact (dispatch s _ _ _ (Arguments.generated h)).trans
    (by rw [output,(accepted_calls h).2])

open GateStudy.Spec.IAP

/-- Specialize the actual calls to a session populated according to
    the claim extraction contract. No route or compiler trace is needed. -/
theorem claims (h : RustAccepted proj (build proj env) config files program)
    (i : Index (proj config)) {key : String} {x : Condition Allow}
    (oidc : ((proj config).policies.get i).kind = .oidc key x) :
    ∃ c ∈ (proj config).clients, c.schema.registration = key ∧
      ∀ (id client : Usize) (s : reader.Snapshot) subject docs grants, id.val = i.val →
      project s = extractedSlots c.schema subject docs grants →
      let session : Session := ⟨c.schema,subject,evidence c.schema docs grants⟩
      run files.policies id client s =
        .ok (some (client.val == (proj config).providers.idxOf key && match named x with
          | .loginOnly => true
          | .require p => evalNamed c session p),
          observed (project s) client.val (Native.lookup (table h.nix) id.val)) := by
  obtain ⟨_,c,mem,reg,agrees⟩ := named_claims h i oidc
  refine ⟨c,mem,reg,?_⟩
  intro id client s subject docs grants index snap
  rw [accepted h,← (accepted_source h).2,index,snap,agrees]
  cases named x <;> rfl

end GateStudy.Runtime
#print axioms GateStudy.Runtime.tokens
#print axioms GateStudy.Runtime.dispatch
#print axioms GateStudy.Runtime.accepted
#print axioms GateStudy.Runtime.claims
