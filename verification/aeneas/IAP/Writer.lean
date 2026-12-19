import Generator
import Contract.Predicate

open Aeneas Aeneas.Std Aeneas.Std.WP generator

namespace GateStudy.EmitterProof

def decode (v : Str) : String :=
  let bytes := (Slice.val (α := U8) v).map (fun x => UInt8.ofNat x.val)
  (String.fromUTF8? bytes.toByteArray).getD ""

private theorem bytes_list (b : ByteArray) : b.toList = b.data.toList := by
  have loop (i : Nat) (r : List UInt8) (hi : i ≤ b.size) :
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    fun_induction ByteArray.toList.loop b i r with
    | case1 i r h ih =>
      rw [ih (by omega), List.reverse_cons, List.append_assoc]
      have ht : i < b.data.toList.length := by rw [Array.length_toList]; exact h
      rw [List.drop_eq_getElem_cons ht]
      simp only [List.singleton_append, List.append_cancel_left_eq, List.cons.injEq, and_true]
      simp [ByteArray.get!, h]
    | case2 i r h =>
      have e : i = b.data.toList.length := by rw [Array.length_toList]; exact Nat.le_antisymm hi (by exact Nat.le_of_not_lt h)
      simp [e]
  simpa [ByteArray.toList] using loop 0 [] (Nat.zero_le _)

theorem decode_bytes (s : String) (v : Slice U8)
    (bytes : v.val = s.toByteArray.toList.map (fun x => (⟨x.toBitVec⟩ : U8))) :
    decode v = s := by
  have eq : s.toByteArray.data.toList.toByteArray = s.toByteArray := by
    apply ByteArray.ext
    apply Array.ext'
    exact List.toList_data_toByteArray
  unfold decode
  simp only [bytes, List.map_map, Function.comp_def, bytes_list]
  change (String.fromUTF8? (s.toByteArray.data.toList.map
    (fun x => UInt8.ofNat x.toNat)).toByteArray).getD "" = s
  simp [eq, String.fromUTF8?, s.isValidUTF8]

@[simp] theorem decode_toStr (s : String) (h) : decode (toStr s h) = s := by
  apply decode_bytes
  simp [toStr]

def scalar (ch : Char) : U32 := ⟨ch.val.toBitVec⟩

@[simp] theorem scalar_val (ch : Char) : (scalar ch).val = ch.toNat := rfl

/-- Interpretation of the standard library adapter implemented on String.
    The extractor still sees every branch that decides what to append. -/
def writer : emitter.Writer String (List Char) where
  same a b := .ok (decode a == decode b)
  code ch := .ok (scalar ch)
  chars s := .ok (decode s).toList
  next cs := .ok (cs.head?, cs.tail)
  text out s := .ok (out ++ decode s)
  decimal out i := .ok (out ++ toString i.val)
  character out ch := .ok (out.push ch)
  unicode out ch := .ok (out ++ ("\\u{" ++ String.ofList (Nat.toDigits 16 ch.toNat) ++ "}"))

@[simp] theorem out_text (out : String) (v : Str) :
    writer.text out v = .ok (out ++ decode v) := rfl
@[simp] theorem out_decimal (out : String) (i : Usize) :
    writer.decimal out i = .ok (out ++ toString i.val) := rfl
@[simp] theorem out_char (out : String) (ch : Char) :
    writer.character out ch = .ok (out ++ String.singleton ch) := by
  change Result.ok (out.push ch) = _
  rw [String.push_eq_append]
@[simp] theorem same (a b : Str) : writer.same a b = .ok (decode a == decode b) := rfl

private theorem chars_correct (cs : List Char) (out : String) :
    emitter.literal_loop writer cs out =
      .ok (cs.foldl (fun s ch => s ++ Native.escape ch) out) := by
  induction cs generalizing out with
  | nil => rw [emitter.literal_loop.eq_def]; simp [writer]
  | cons ch cs ih =>
    rw [emitter.literal_loop.eq_def]
    have quote : scalar ch = 34#u32 ↔ ch = '"' :=
      ⟨fun e => Char.toNat_inj.mp (congrArg UScalar.val e), fun e => by subst ch; rfl⟩
    have slash : scalar ch = 92#u32 ↔ ch = '\\' :=
      ⟨fun e => Char.toNat_inj.mp (congrArg UScalar.val e), fun e => by subst ch; rfl⟩
    simp [show writer.next (ch::cs) = .ok (some ch, cs) from rfl,
      show writer.code ch = .ok (scalar ch) from rfl, quote, slash, Native.escape,
      -String.append_singleton, String.push_eq_append, ih, String.append_assoc]
    have unicode : ∀ s, writer.unicode s ch = .ok (s ++
      ("\\u{" ++ String.ofList (Nat.toDigits 16 ch.toNat) ++ "}")) := fun _ => rfl
    by_cases a : 32 ≤ ch.toNat <;> by_cases b : ch.toNat ≤ 126 <;>
      simp [a, b, unicode, String.append_assoc] <;>
      split <;> simp_all <;> split <;> simp_all

theorem literal_correct (out : String) (value : Str) :
    emitter.literal writer out value = .ok (out ++ Native.quote (decode value)) := by
  have pre (cs : List Char) (s : String) :
      cs.foldl (fun st c => st ++ Native.escape c) (out ++ s) =
        out ++ cs.foldl (fun st c => st ++ Native.escape c) s := by
    induction cs generalizing s with
    | nil => rfl
    | cons c cs ih => simp only [List.foldl_cons, String.append_assoc]; exact ih _
  have q : String.singleton '"' = "\"" := rfl
  simp [emitter.literal, show writer.chars value = .ok (decode value).toList from rfl,
    chars_correct, pre, Native.quote, String.foldl_eq_foldl_toList, -String.append_singleton,
    String.push_eq_append, String.append_assoc, q]

theorem read_at {T : Type} {xs : Slice T} {i : Usize} {x : T}
    (h : xs.val[i.val]? = some x) : Slice.index_usize xs i = .ok x := by
  simp [Slice.index_usize, h]

theorem advance {T : Type} {xs : Slice T} {i : Usize} (h : i.val < xs.val.length) :
    ∃ j : Usize, (i + 1#usize : Result Usize) = Result.ok j ∧ j.val = i.val + 1 := by
  have room : i.val + (1#usize).val ≤ Usize.max := by
    have cap := xs.property
    simp
    omega
  change ∃ j, UScalar.add i 1#usize = Result.ok j ∧ _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  split <;> simp_all [Usize.max, Usize.numBits]; omega

end GateStudy.EmitterProof
