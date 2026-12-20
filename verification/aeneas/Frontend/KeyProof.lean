import Frontend.RankProof
open Aeneas Aeneas.Std GateStudy.Loops GateStudy.Spec GateStudy.Spec.Routing GateStudy.PriorityProof
namespace GateStudy.KeyProof

def bytes (xs : List U8) := xs.map (fun b => UInt8.ofNat b.val)

def encoded (xs : List U8) := (bytes xs).flatMap fun b =>
  if b < 128 then [b] else Path.escape b

private theorem count (path : Slice U8) (i d out : Usize) (xs : List U8)
    (tail : path.val.drop i.val = xs)
    (run : priority.key_loop path d i = .ok out) :
    out.val + xs.length = d.val + (encoded xs).length := by
  induction xs generalizing i d with
  | nil =>
    have stop : ¬ i < path.len := by simpa using tail
    rw [priority.key_loop.eq_def] at run
    simp [stop] at run
    simp [run, encoded, bytes]
  | cons x xs ih =>
    obtain ⟨lt,cell,j,inc,rest⟩ := slice_step tail
    rw [priority.key_loop.eq_def] at run
    simp only [ite_eq_left lt,cell,bind_ok] at run
    obtain ⟨next,h,run⟩ := bind_inv run
    simp only [inc,bind_ok] at run
    have step := ih j next rest run
    have cap : x.val < 256 := by scalar_tac
    have small : UInt8.ofNat x.val < 128 ↔ ¬x ≥ 128#u8 := by
      rw [UInt8.lt_iff_toNat_lt]
      change (UInt8.ofNat x.val).toNat < 128 ↔ _
      rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt cap]
      change x.val < 128 ↔ ¬128 ≤ x.val
      omega
    simp only [encoded,bytes] at step ⊢
    simp only [List.length_cons,List.map_cons,List.flatMap_cons,List.length_append,small]
    by_cases high : x ≥ 128#u8
    · simp only [ite_eq_left high,lift,bind_ok,Usize.checked_add] at h
      have spec := core.num.checked_add_UScalar_bv_spec d 2#usize
      cases e : core.num.checked_add_UScalar d 2#usize with
      | none => rw [e] at h; change Result.fail .panic = Result.ok next at h; simp at h
      | some z =>
        rw [e] at h spec
        change Result.ok z = Result.ok next at h
        simp at h
        subst next
        have val : z.val = d.val + 2 := spec.2.1
        simp only [high,not_true_eq_false,ite_false,show ∀ b, (Path.escape b).length = 3 from fun _ => rfl]
        omega
    · simp only [ite_eq_right high] at h
      simp at h
      subst next
      simp only [high,not_false_eq_true,ite_true,List.length_cons,List.length_nil]
      omega

abbrev Key := U8 × Usize × Usize

def Represents : Matcher → priority.Kind → Slice U8 → Prop
  | .exact _, .Exact, _ => True
  | .pattern .., .Regex, _ => True
  | .prefixPath text, .Prefix, path => bytes path.val = Path.bytes text
  | _, _, _ => False

theorem correct {m : Matcher} {k : priority.Kind} {path : Slice U8} {id : Usize} {key : Key}
    (input : Represents m k path) (run : priority.key k path id = .ok key) :
    key.1.val = kind m ∧ key.2.1.val = depth m ∧ key.2.2 = id := by
  cases m <;> cases k <;> simp [Represents] at input
  · simp [priority.key] at run
    subst key
    exact ⟨rfl,rfl,rfl⟩
  · simp [priority.key] at run
    subst key
    exact ⟨rfl,rfl,rfl⟩
  · unfold priority.key at run
    obtain ⟨out,h,ret⟩ := bind_inv run
    simp at ret
    subst key
    refine ⟨rfl,?_,rfl⟩
    have length := count path 0#usize path.len out path.val rfl h
    rw [show path.len.val = path.val.length from rfl, encoded, input] at length
    exact Nat.add_right_cancel (length.trans (Nat.add_comm _ _))

def le (a b : Key) :=
  a.1.val < b.1.val ∨ (a.1.val = b.1.val ∧
    (b.2.1.val < a.2.1.val ∨ (a.2.1.val = b.2.1.val ∧ a.2.2.val ≤ b.2.2.val)))

variable {n : Nat} {rs : Rules n}

/-- The standard library sort contract requires no stability assumption. -/
structure Sorted (rules : Rules n) where
  key : Fin n → Key
  calls : ∀ i, ∃ k path id, Represents (rules i).matcher k path ∧ id.val = i.val ∧
    priority.key k path id = .ok (key i)
  indices : List (Fin n)
  perm : indices.Perm (List.finRange n)
  sorted : indices.Pairwise (fun i j => le (key i) (key j))

theorem order (s : Sorted rs) : s.indices = RankProof.ranked rs := by
  have unique : s.indices.Pairwise (· ≠ ·) := s.perm.nodup_iff.mpr (List.nodup_finRange n)
  have strict : s.indices.Pairwise (earlier rs) := by
    refine (s.sorted.and unique).imp ?_
    intro i j h
    obtain ⟨cmp,ne⟩ := h
    obtain ⟨_,_,_,ki,ii,hi⟩ := s.calls i
    obtain ⟨_,_,_,kj,ij,hj⟩ := s.calls j
    obtain ⟨ai,di,bi⟩ := correct ki hi
    obtain ⟨aj,dj,bj⟩ := correct kj hj
    have diff : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    simp only [le,ai,di,bi,ii,aj,dj,bj,ij] at cmp
    unfold earlier
    omega
  refine List.Perm.eq_of_pairwise ?_ strict (RankProof.ordered rs)
    (s.perm.trans (List.mergeSort_perm _ _).symm)
  intro i j _ _ a b
  unfold earlier at a b
  omega

#print axioms correct
#print axioms order
end GateStudy.KeyProof
