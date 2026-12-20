import Shared.PlanText
import Shared.ModuleProof
import Emit.TableText

open GateStudy.ModuleProof
namespace GateStudy.ModuleText

open TableText (eat eat_ok)

def start (i : Nat) :=
  (if i = 0 then "" else ", ") ++ "Selector { run:host_" ++ toString i ++ ", plans:&["

def array := "static SELECTORS: [Selector; SITE.hosts.len()] = ["

def slots : Nat → Nat → List Char → Bool
  | 0, _, xs => xs == "];\n".toList
  | n+1, i, xs =>
    match eat (start i) xs with
    | none => false
    | some ys =>
      match PlanText.rows (ys.length+1) ys with
      | none => false
      | some (_,rest) => slots n (i+1) rest

theorem slots_ok (hs : List Host) (i : Nat)
    (gen : ∀ h ∈ hs, PlanText.Generated h.plans) :
    slots hs.length i ((entries i hs).toList ++ "];\n".toList) = true := by
  induction hs generalizing i with
  | nil => rfl
  | cons h hs ih =>
    let tail := (entries (i+1) hs).toList ++ "];\n".toList
    obtain ⟨ts,hit⟩ := PlanText.framed (gen h (by simp)) tail
    rw [List.length_cons,slots,entries,show entry i h = start i ++ h.plans ++ "] }" from rfl]
    simp only [String.toList_append,List.append_assoc,eat_ok]
    change (match PlanText.rows ((h.plans.toList ++ (']'::' '::'}'::tail)).length+1)
        (h.plans.toList ++ (']'::' '::'}'::tail)) with
      | none => false
      | some (_,rest) => slots hs.length (i+1) rest) = true
    rw [hit]
    exact ih _ fun x hx => gen x (List.mem_cons_of_mem h hx)

variable {A : Type u} (body : List Char → Option (A × List Char))

def afterHeader (input : Option (List Char)) : Option (A × List Char) :=
  match input with
  | none => none
  | some ys => match body ys with
    | some (a,'}'::'\n'::rest) => some (a,rest)
    | _ => none

def one (i : Nat) (xs : List Char) := afterHeader body (eat (header i) xs)

def defs : Nat → Nat → List Char → Option (List A × List Char)
  | 0, _, _ => none
  | fuel+1, i, xs =>
    if xs.head? = some 's' then some ([],xs)
    else do
      let (a,rest) ← one body i xs
      let (remaining,tail) ← defs fuel (i+1) rest
      return (a::remaining,tail)

def read (file : ByteArray) : Option (List A) :=
  match String.fromUTF8? file with
  | none => none
  | some s => match defs body (s.length+1) 0 s.toList with
    | none => none
    | some (remaining,rest) => match eat array rest with
      | none => none
      | some xs => if slots remaining.length 0 xs then some remaining else none

def Frame (h : Host) (a : A) := ∀ tail, body ((code h).toList ++ tail) = some (a,tail)

def Indexed (hs : List Host) (xs : List A) : Prop :=
  xs.length = hs.length ∧ ∀ i (hi : i < hs.length),
    ∃ a, xs[i]? = some a ∧ Frame body hs[i] a

private theorem one_ok (i : Nat) (pre input rest : List Char) (a : A)
    (first : eat (header i) pre = some input)
    (second : body input = some (a,'}'::'\n'::rest)) :
    one body i pre = some (a,rest) := by
  rw [one,first]
  simp only [afterHeader,second]

private theorem step (h : Host) (rest tail : List Char) (n i : Nat) (a : A) (xs : List A)
    (hit : Frame body h a)
    (more : defs body n (i+1) rest = some (xs,tail)) :
    defs body (n+1) i ((function i h).toList ++ rest) = some (a::xs,tail) := by
  have hd : ((function i h).toList ++ rest).head? ≠ some 's' := by
    simp only [function,header,String.toList_append,List.append_assoc]
    change some '#' ≠ some 's'
    decide
  have parsed : one body i ((function i h).toList ++ rest) = some (a,rest) := by
    unfold Frame at hit
    simp only [function,String.toList_append,List.append_assoc]
    apply one_ok body _ _ _ _ _ (eat_ok (header i) _)
    rw [hit]
    rfl
  rw [defs,ite_eq_right hd,parsed]
  simp only [Option.bind_eq_bind,Option.bind_some,more,pure]

theorem defs_ok (hs : List Host) (i fuel : Nat) (table : String)
    (gen : ∀ h ∈ hs, ∃ a, Frame body h a) (room : (functions i hs).length < fuel) :
    ∃ xs, defs body fuel i ((functions i hs).toList ++ (footer table).toList) =
      some (xs,(footer table).toList) ∧ Indexed body hs xs := by
  induction hs generalizing i fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ =>
      have hd : (footer table).toList.head? = some 's' := by
        simp only [footer,String.toList_append,List.append_assoc]
        rfl
      refine ⟨[],?_,rfl,by simp⟩
      rw [functions,show "".toList = [] from rfl,List.nil_append]
      rw [defs,ite_eq_left hd]
  | cons h hs ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [functions,function,String.length_append,show "}\n".length = 2 from rfl] at room
      obtain ⟨a,ha⟩ := gen h (by simp)
      obtain ⟨remaining,rest,len,idx⟩ := ih (i+1) n (fun x hx => gen x (List.mem_cons_of_mem h hx)) (by omega)
      refine ⟨a::remaining,?_,by simp [len],?_⟩
      · rw [functions,String.toList_append,List.append_assoc]
        exact step body h _ _ _ _ _ _ ha rest
      · intro j hj
        cases j with
        | zero => exact ⟨a,rfl,ha⟩
        | succ k => exact idx k (Nat.lt_of_succ_lt_succ hj)

theorem roundtrip (hs : List Host)
    (gen : ∀ h ∈ hs, PlanText.Generated h.plans ∧ ∃ a, Frame body h a) :
    ∃ xs, read body (source hs).toUTF8 = some xs ∧ Indexed body hs xs := by
  have utf (s : String) : String.fromUTF8? s.toUTF8 = some s := by
    have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
    simp only [String.fromUTF8?,h,↓reduceDIte]
    rfl
  obtain ⟨xs,hit,idx⟩ := defs_ok body hs 0 ((source hs).length+1) (entries 0 hs)
    (fun h mem => (gen h mem).2) (by rw [source,String.length_append]; omega)
  refine ⟨xs,?_,idx⟩
  rw [read,utf]
  simp only [source,String.toList_append] at hit ⊢
  rw [hit]
  have table := slots_ok hs 0 (fun h mem => (gen h mem).1)
  simp only [footer,String.toList_append,List.append_assoc,← show array =
    "static SELECTORS: [Selector; SITE.hosts.len()] = [" from rfl,eat_ok,idx.1,table,↓reduceIte]

end GateStudy.ModuleText
#print axioms GateStudy.ModuleText.slots_ok
#print axioms GateStudy.ModuleText.defs_ok
#print axioms GateStudy.ModuleText.roundtrip
