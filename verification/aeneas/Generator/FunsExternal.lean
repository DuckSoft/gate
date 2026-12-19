import Generator.Types

open Aeneas Aeneas.Std

/-- Borrow the UTF-8 bytes of the owned string, preserving the length.
    Model the Rust allocation bound explicitly. -/
@[rust_fun "alloc::string::{alloc::string::String}::as_str"]
def alloc.string.String.as_str (s : String) : Result Str :=
  let bytes := s.toByteArray.toList.map (fun x => (⟨x.toBitVec⟩ : U8))
  if h : bytes.length ≤ Usize.max then .ok (Slice.from bytes h)
  else .fail .integerOverflow
