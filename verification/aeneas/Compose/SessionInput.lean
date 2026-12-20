import Compose.ReaderDecision

open Aeneas Aeneas.Std GateStudy.Spec GateStudy.Spec.IAP GateStudy.ReaderDecision
open GateStudy.EmitterProof
namespace GateStudy.SessionInput

/-- Sizes for the slice constructors used by the extracted ABI. String
    elements in the claim vectors are already modeled as Lean strings. -/
structure Fits (s : Session) : Prop where
  subject : s.subject.toByteArray.size ≤ Usize.max
  fields : s.schema.keys.length ≤ Usize.max
  values : ∀ k ∈ s.schema.keys, (s.values k).length ≤ Usize.max

def rows (s : Session) (h : Fits s) :=
  s.schema.keys.attach.map fun k => alloc.vec.Vec.from (s.values k.val) (h.values _ k.property)

def snapshot (s : Session) (h : Fits s) : reader.Snapshot where
  subject := Slice.from (s.subject.toByteArray.toList.map (fun x => (⟨x.toBitVec⟩ : U8)))
    (by simpa [bytes_list] using h.subject)
  slots := Slice.from (rows s h) (by simpa [rows] using h.fields)

theorem same (s : Session) (h : Fits s) : ReaderProof.project (snapshot s h) = s.slots := by
  have subject : decode (snapshot s h).subject = s.subject :=
    decode_bytes _ _ (Slice.from_val _ _)
  have values : (snapshot s h).slots.val.map (·.val) = s.schema.keys.map s.values := by
    simp [snapshot,rows,Function.comp_def,alloc.vec.Vec.from_val]
  unfold ReaderProof.project Session.slots Policy.byName
  simp only [subject]
  congr 1
  funext i
  have eq := congrArg (fun xs : List (List String) => xs[i]?) values
  simp only [List.getElem?_map] at eq
  exact congrArg (fun x : Option (List String) => x.getD []) eq

def available : Identity → Prop
  | .authenticated s => Fits s
  | _ => True

def login : (who : Identity) → available who → Login
  | .authenticated s,h => .authenticated s.schema (snapshot s h)
  | .anonymous,_ => .anonymous
  | .unavailable,_ => .unavailable

variable {n m : Nat}
def fits (ctx : Context n m) := ∀ schema, available (ctx.identity schema)

def encode (ctx : Context n m) (h : fits ctx) : Inputs n m where
  guards := ctx.guards
  external := ctx.external
  identity schema := login (ctx.identity schema) (h schema)

theorem matchesInput (ctx : Context n m) (h : fits ctx) : Matches (encode ctx h) ctx := by
  refine ⟨rfl,rfl,?_⟩
  have matchLogin (who : Identity) (ok : available who) : Represents (login who ok) who := by
    cases who with
    | anonymous => exact .anonymous
    | unavailable => exact .unavailable
    | authenticated s => exact .authenticated (same s ok)
  exact fun schema => matchLogin _ (h schema)

open GateStudy.Contract GateStudy.FilesProof

theorem compiler {α Config Program : Type} (proj : Config → Input α) (patterns : ReadPattern)
    (env : Environment Config Program) (site : SiteReader α)
    (trace : ∀ c f p (h : RustAccepted proj (build proj env) c f p),
      ∃ ok : PatternsDefined patterns (proj c), Nonempty (StreamLink.BuildTrace site h.nix ok f)) :
    ∀ c f p (h : RustAccepted proj (build proj env) c f p),
      ∃ ok : PatternsDefined patterns (proj c), ∀ j : HostId (proj c),
        ∀ (ctx : Context (routeCount (proj c) j) (proj c).policies.length) (size : fits ctx) raw,
        interpret site f j.val (encode ctx size) raw =
          some (decidePath (meaning h.nix ok j) ctx raw) := by
  intro c f p h
  obtain ⟨ok,correct⟩ := ReaderDecision.compiler proj patterns env site trace c f p h
  exact ⟨ok,fun j ctx size => correct j ctx _ (matchesInput ctx size)⟩

end GateStudy.SessionInput
#print axioms GateStudy.SessionInput.same
#print axioms GateStudy.SessionInput.matchesInput
#print axioms GateStudy.SessionInput.compiler
