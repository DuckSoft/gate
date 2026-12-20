import Compose.SelectorText

open GateStudy.Spec GateStudy.DecisionProof GateStudy.ModuleProof
namespace GateStudy.BodyText

def read (input : List Char) : Option (Selector × List Char) :=
  if input.head? = some 'f' then PlainText.readFrom input
  else match TagText.readFrom input with
    | some (p,tail) => some (.captured p,tail)
    | none => none

variable {n : Nat} {rules : Routing.Rules n}

private theorem plain {flags text} (build : PlainEmitProof.Build rules)
    (render : OuterProof.Render build.locations flags text) (plans : String) :
    ∃ a, ∀ tail, PlainText.readFrom ((code (PlainText.host text plans)).toList ++ tail) =
      some (a,tail) := by
  cases render with
  | direct run =>
    cases Driver.table run with
    | direct w root =>
      have wrote : TableOnly.Wrote (Direct.input w) (PlainText.host _ plans) :=
        ⟨⟨_,_,w.flag,w.printed,rfl,rfl⟩⟩
      exact ⟨_,PlainText.direct_rest wrote⟩
  | @native txt os next out shared blocks run trace start =>
    obtain ⟨prep⟩ := PrepareProof.prepare run
    obtain ⟨_,calls⟩ := trace prep
    obtain ⟨labels,loop⟩ := OuterProof.work calls
    exact ⟨_,PlainText.loop_rest prep.pre start (BindProof.calls loop) plans⟩

theorem framed {host : Host} (emission : SelectorText.Emitted rules host) :
    ∃ a, Built rules a ∧ ∀ tail, read ((code host).toList ++ tail) = some (a,tail) := by
  obtain ⟨a,eq,built⟩ := SelectorText.built emission
  refine ⟨a,built,?_⟩
  intro tail
  cases emission with
  | @plain flags text build render plans _ =>
    obtain ⟨b,h⟩ := plain build render plans
    have hd (xs : List Char) : ((code ⟨false,text,plans⟩).toList ++ xs).head? = some 'f' := by
      simp only [ModuleProof.code,Bool.false_eq_true,↓reduceIte,String.toList_append]
      rfl
    have first := hd []
    have hit := h []
    simp only [List.append_nil,PlainText.host] at first hit
    simp only [SelectorText.read,first,↓reduceIte,PlainText.read,hit,Option.some.injEq] at eq
    subst a
    simp only [read,hd,↓reduceIte]
    exact h tail
  | @captured L c t mixed size text g r build reduce layout checked bank calls plans _ =>
    obtain ⟨program,_,printed,_⟩ := TagDriver.emitted calls
    have hd (xs : List Char) : (text.toList ++ xs).head? ≠ some 'f' := by
      cases printed with
      | native =>
        simp only [String.toList_append,List.append_assoc]
        change some 'l' ≠ some 'f'
        decide
      | packed =>
        simp only [PackedText.source,ByteText.source,ByteText.literal,String.toList_append,List.append_assoc]
        change some 's' ≠ some 'f'
        decide
    have first := hd []
    simp only [List.append_nil] at first
    change SelectorText.read text = some a at eq
    simp only [SelectorText.read,first,↓reduceIte,TagText.roundtrip printed,Option.some.injEq] at eq
    subst a
    change read (text.toList ++ tail) = _
    simp only [read,hd,↓reduceIte,TagText.rest printed]

end GateStudy.BodyText
#print axioms GateStudy.BodyText.framed
