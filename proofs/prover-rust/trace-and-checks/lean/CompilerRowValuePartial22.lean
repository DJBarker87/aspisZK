import CompilerRowCopyHelperV1_22
import ValueBlock12
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem value_block_partial22 (platform : I1.PlatformWord64) (values : Aeneas.Std.Array U32 3#usize) out
    (h : write_value_block values = ok out) :
    ∃ part, aspis_r0_writer_copies.m31_sub values[0]! values[1]! = ok part ∧ out[98]! = part ∧ out[112]! = part := by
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
  have e0 : v0 = values[0]! := by simpa using index_read _ _ _ h0
  have e1 : v1 = values[1]! := by simpa using index_read _ _ _ h1
  refine ⟨part,?_,?_,?_⟩
  · rw [← e0,← e1]; exact hpart
  · rw [reads 98 (by decide)]; simp
  · rw [reads 112 (by decide)]; simp


#print axioms value_block_partial22
end I2
