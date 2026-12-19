import Refinement

/- The documents here have passed issuer, token and UserInfo subject
   validation. An authentication failure never constructs a session.
   Scoped fields read one literal top-level key from one document. -/
namespace GateStudy.Spec.IAP
open GateStudy.Policy

inductive Source where
  | idToken
  | userInfo
  deriving DecidableEq

structure Claim where
  key : String
  source : Source
  kind : Kind
  needs : Scopes := []
  deriving DecidableEq

structure Schema where
  -- Abstract host/client registration identity. Policy text is not part of it.
  registration : String
  requested : Scopes
  fields : List Claim
  deriving DecidableEq

structure Client where
  schema : Schema
  group : Option String := none

def Schema.keys (s : Schema) := s.fields.map Claim.key

def Client.valid (c : Client) : Bool :=
  decide c.schema.keys.Nodup &&
  c.schema.fields.all (fun f =>
    f.key != "sub" && f.needs.all (c.schema.requested.contains ·)) &&
  match c.group with
  | none => true
  | some key => decide (Claim.mk key .idToken .strs [] ∈ c.schema.fields)

theorem unique_keys {c : Client} (h : c.valid) : c.schema.keys.Nodup := by
  simp only [Client.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

abbrev Documents := Source → String → Raw
abbrev Evidence := String → List String

structure Grants where
  original : Option Scopes
  current : Option Scopes

def Claim.values (docs : Documents) (g : Grants) (f : Claim) : List String :=
  if eligible f.needs g.original g.current then extract f.kind (docs f.source f.key)
  else []

def evidence (s : Schema) (docs : Documents) (g : Grants) : Evidence := fun key =>
  match s.fields.find? (fun f => f.key == key) with
  | none => []
  | some f => f.values docs g

structure Session where
  schema : Schema
  subject : String
  values : Evidence

def Session.slots (s : Session) : Snapshot :=
  byName s.subject s.schema.keys s.values

/-- The list representation built by walking the extraction schema in order. -/
def extractedSlots (s : Schema) (sub : String) (docs : Documents) (g : Grants) : Snapshot :=
  let slots := s.fields.map (Claim.values docs g)
  ⟨sub, fun i => slots[i]?.getD []⟩

private theorem find_field {fs : List Claim} (keys : (fs.map Claim.key).Nodup)
    {f : Claim} (mem : f ∈ fs) : fs.find? (fun a => a.key == f.key) = some f := by
  induction fs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at keys
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · have ne : x.key ≠ f.key := fun eq => keys.1 (List.mem_map.mpr ⟨f,tail,eq.symm⟩)
      simp [ne, ih keys.2 tail]

theorem extraction_agrees (s : Schema) (sub : String) (docs : Documents) (g : Grants)
    (keys : s.keys.Nodup) :
    extractedSlots s sub docs g = (Session.mk s sub (evidence s docs g)).slots := by
  have ordered : s.fields.map (Claim.values docs g) = s.keys.map (evidence s docs g) := by
    rw [Schema.keys, List.map_map]
    apply List.map_congr_left
    intro f mem
    simp [evidence, find_field keys mem]
  unfold extractedSlots
  rw [ordered]
  simp [Session.slots, byName]

def Subset (weak strong : Evidence) : Prop :=
  ∀ k x, x ∈ weak k → x ∈ strong k

theorem narrower_grants (s : Schema) (docs : Documents) {g g' : Grants}
    (original : ∀ x, granted g'.original x = true → granted g.original x = true)
    (current : ∀ x, granted g'.current x = true → granted g.current x = true) :
    Subset (evidence s docs g') (evidence s docs g) := by
  intro k x
  unfold evidence
  cases s.fields.find? (fun a => a.key == k) with
  | none => exact id
  | some f =>
    simp [Claim.values]
    exact fun ok mem => ⟨scope_shrink original current ok, mem⟩

end GateStudy.Spec.IAP
