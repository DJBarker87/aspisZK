import ValueRawLoop12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem update_read_if12 {α : Type} [Inhabited α] {n : Usize}
    (a b : Aeneas.Std.Array α n) i x j (hj : j < a.length)
    (h : Aeneas.Std.Array.update a i x = ok b) :
    b[j]! = if i.val=j then x else a[j]! := by
  by_cases he : i.val=j
  · rw [if_pos he,←he]
    exact update_read_written a b i x (by omega) h
  · rw [if_neg he]
    exact update_read_frame a b i x j he h

def ValueBlockReads12 (values : Aeneas.Std.Array U32 3#usize)
    (block : Aeneas.Std.Array U32 256#usize) : Prop :=
  (∀ k, k < 3 → block[32*k+10]! = values[k]!) ∧
  block[96]! = values[0]! ∧ block[97]! = values[1]! ∧ block[113]! = values[2]! ∧ block[98]! = block[112]!

theorem value_block_reads12 (platform : I1.PlatformWord64) values out
    (h : write_value_block values = ok out) : ValueBlockReads12 values out := by
  have mul6 : Usize.wrapping_mul 6#usize 16#usize = 96#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_mul_small platform 6#usize 16#usize (by decide)]
    rfl
  have mul7 : Usize.wrapping_mul 7#usize 16#usize = 112#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_mul_small platform 7#usize 16#usize (by decide)]
    rfl
  have add1 : Usize.wrapping_add 96#usize 1#usize = 97#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_add_small platform 96#usize 1#usize (by decide)]
    rfl
  have add2 : Usize.wrapping_add 96#usize 2#usize = 98#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_add_small platform 96#usize 2#usize (by decide)]
    rfl
  have add3 : Usize.wrapping_add 112#usize 1#usize = 113#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_add_small platform 112#usize 1#usize (by decide)]
    rfl
  unfold write_value_block at h
  obtain ⟨block,hloop,h⟩ := I1.bind_returns _ _ _ h
  have rawreads := value_raw_loop12 platform values _ block hloop
  obtain ⟨v0,h0,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v1,h1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨part,hpart,h⟩ := I1.bind_returns _ _ _ h
  simp only [lift,bind_ok,mul6,mul7,add1,add2,add3] at h
  obtain ⟨b2,h96,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3,h97,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4,h98,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b5,h112,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v2,h2,h⟩ := I1.bind_returns _ _ _ h
  try simp only [lift,bind_ok,mul6,mul7,add1,add2,add3] at h
  have reads j (hj : j < 256) : out[j]! =
      if (113:Nat)=j then v2 else if (112:Nat)=j then part else if (98:Nat)=j then part else
      if (97:Nat)=j then v1 else if (96:Nat)=j then v0 else block[j]! := by
    rw [update_read_if12 b5 out 113#usize v2 j (by simpa [Array.length] using hj) h,
      update_read_if12 b4 b5 112#usize part j (by simpa [Array.length] using hj) h112,
      update_read_if12 b3 b4 98#usize part j (by simpa [Array.length] using hj) h98,
      update_read_if12 b2 b3 97#usize v1 j (by simpa [Array.length] using hj) h97,
      update_read_if12 block b2 96#usize v0 j (by simpa [Array.length] using hj) h96]
    rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k hk
    rw [reads (32*k+10) (by omega)]
    split_ifs <;> try omega
    exact rawreads k hk
  · rw [reads 96 (by decide)]
    simpa using index_read _ _ _ h0
  · rw [reads 97 (by decide)]
    simpa using index_read _ _ _ h1
  · rw [reads 113 (by decide)]
    simpa using index_read _ _ _ h2
  · rw [reads 98 (by decide),reads 112 (by decide)]
    simp

#print axioms update_read_if12
#print axioms value_block_reads12
end I2
