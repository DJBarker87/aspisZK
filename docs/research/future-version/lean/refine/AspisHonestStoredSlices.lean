import AspisHonestMergedOrder

/-! Symbolic byte layout lemmas. No concrete stored proof is reduced. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestStoredSlices
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1.OraclePortCompactDraft

theorem middle (a b c : Bytes) : slice (a ++ b ++ c) a.length b.length = b := by
  rw [slice, List.append_assoc, List.drop_left, List.take_left]

theorem before_suffix (a b : Bytes) (off n : Nat) (bound : off+n ≤ a.length) :
    slice (a ++ b) off n = slice a off n := by
  simp only [slice, List.drop_append, List.take_append]
  have h : n ≤ (a.drop off).length := by simp only [List.length_drop]; omega
  rw [Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]

/-- The n-th fixed-width chunk, with arbitrary suffix. -/
theorem chunk (bs : List Bytes) (width : Nat) (sizes : ∀ b ∈ bs, b.length = width)
    (i : Nat) (hi : i < bs.length) (extra : Bytes) :
    slice (bs.flatten ++ extra) (i*width) width = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    have hb := sizes b (by simp)
    have ht : ∀ b ∈ bs, b.length = width := fun x hx => sizes x (by simp [hx])
    cases i with
    | zero =>
      simp only [Nat.zero_mul, slice, List.drop_zero, List.flatten_cons, List.append_assoc,
        List.getElem_cons_zero]
      rw [← hb, List.take_left]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      have hs : (i+1)*width = b.length + i*width := by rw [Nat.add_mul, Nat.one_mul, hb, Nat.add_comm]
      simp only [List.flatten_cons, List.append_assoc, slice, hs, ← List.drop_drop,
        List.drop_left, List.getElem_cons_succ]
      exact ih ht i hi'

theorem ofFn_chunk {n : Nat} (b : Fin n → Bytes) (width : Nat)
    (sizes : ∀ i, (b i).length = width) (i : Fin n) (extra : Bytes) :
    slice ((List.ofFn b).flatten ++ extra) (i.val*width) width = b i := by
  have h := chunk (List.ofFn b) width (by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact sizes j) i.val (by simpa using i.isLt) extra
  simpa using h

#print axioms middle
#print axioms before_suffix
#print axioms chunk
#print axioms ofFn_chunk
end AspisRefine.HonestStoredSlices
