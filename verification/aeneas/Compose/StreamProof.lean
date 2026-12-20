import Shared.ModuleProof
import Shared.PlanProof

open Aeneas Aeneas.Std GateStudy.Loops GateStudy.ModuleProof
namespace GateStudy.StreamProof

variable {H C R : Type}

abbrev Compiler (H C : Type) := core.ops.function.Fn C (Usize × H) (Bool × String × String)
abbrev Record (R : Type) := core.ops.function.FnMut R (Bool × Usize × Usize) Unit

variable (fn : Compiler H C) (record : Record R) (compile : C)

def Produced (offset : Nat) (xs : List H) (hs : List Host) :=
  ∃ len : hs.length = xs.length, ∀ j (hj : j < xs.length),
    ∃ i : Usize, i.val = offset + j ∧
      let h := hs[j]'(by omega)
      fn.call compile (i,xs[j]) = .ok (h.tagged,h.body,h.plans)

theorem stream_loop (hosts : Slice H) (i : Usize) (xs : List H)
    (tail : hosts.val.drop i.val = xs) (log : R) (s t src table out : String) (v : Str)
    (run : selectors.stream_loop buffer fn record hosts s t compile log i = .ok (src,table))
    (view : alloc.string.String.as_str table = .ok v)
    (last : selectors.finish buffer src v = .ok out) :
    ∃ hs ranges, Produced fn compile i.val xs hs ∧ Calls i.val hs s t ranges out := by
  induction xs generalizing i log s t with
  | nil =>
    have ended : ¬ i < hosts.len := by simpa using (List.drop_eq_nil_iff.mp tail)
    rw [selectors.stream_loop.eq_def] at run
    simp only [ite_eq_right ended] at run
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    have eq := PlanProof.borrowed view
    exact ⟨[],[],⟨rfl,by simp⟩,eq ▸ Calls.done last⟩
  | cons x xs ih =>
    obtain ⟨lt,cell,k,inc,rest⟩ := slice_step tail
    rw [selectors.stream_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok] at run
    obtain ⟨⟨tagged,body,plans⟩,compiled,run⟩ := bind_inv run
    obtain ⟨b,hb,run⟩ := bind_inv run
    obtain ⟨p,hp,run⟩ := bind_inv run
    obtain ⟨⟨⟨start,stop⟩,mid,rows⟩,written,run⟩ := bind_inv run
    obtain ⟨⟨_,next⟩,_,run⟩ := bind_inv run
    simp only [inc,bind_ok] at run
    obtain ⟨hs,ranges,⟨len,items⟩,calls⟩ := ih k rest next mid rows run
    rw [next_inv inc] at calls
    refine ⟨⟨tagged,_,_⟩::hs,_,⟨by simp [len],?_⟩,Calls.more written calls⟩
    intro j hj
    cases j with
    | zero =>
      refine ⟨i,rfl,?_⟩
      simpa only [List.getElem_cons_zero,PlanProof.borrowed hb,PlanProof.borrowed hp] using compiled
    | succ j =>
      obtain ⟨idx,offset,h⟩ := items j (Nat.lt_of_succ_lt_succ hj)
      rw [next_inv inc] at offset
      exact ⟨idx,by omega,h⟩


theorem stream (hosts : Slice H) (log : R) (src table out : String) (v : Str)
    (run : selectors.stream buffer fn record hosts "" "" compile log = .ok (src,table))
    (view : alloc.string.String.as_str table = .ok v)
    (last : selectors.finish buffer src v = .ok out) :
    ∃ hs ranges, Produced fn compile 0 hosts.val hs ∧ Calls 0 hs "" "" ranges out :=
  stream_loop fn record compile hosts 0#usize hosts.val (by simp) log "" "" src table out v
    run view last

end GateStudy.StreamProof
#print axioms GateStudy.StreamProof.stream_loop
#print axioms GateStudy.StreamProof.stream
