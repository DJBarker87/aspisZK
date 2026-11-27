import AspisDigDivisionSource

/-! Width-generic S1 index bounds. The same emitted expressions occur in the
four-digit and eight-digit rank loops, base-P carry and bounded query scan. -/
set_option autoImplicit false
namespace AspisRefine.SamplerBounds
open Aeneas Aeneas.Std

theorem small_increment (i : Usize) (hi : i.val < 64) :
    (Usize.wrapping_add i 1#usize).val = i.val+1 := by
  have hs : 64 < Usize.size := by simpa using (64#usize).hSize
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  simpa only [UScalar.size_UScalarTyUsize, show (1#usize).val = 1 by simp] using
    (show i.val+1 < Usize.size by omega)

theorem word_offset (i : Usize) (hi : i.val < 8) :
    (Usize.wrapping_mul 4#usize i).val = 4*i.val := by
  have hs : 32 < Usize.size := by simpa using (32#usize).hSize
  rw [Usize.wrapping_mul_val_eq]
  apply Nat.mod_eq_of_lt
  simpa only [UScalar.size_UScalarTyUsize, show (4#usize).val = 4 by simp] using
    (show 4*i.val < Usize.size by omega)

theorem word_byte_offset (i k : Usize) (hi : i.val < 8) (hk : k.val ≤ 3) :
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) k).val = 4*i.val+k.val ∧
    4*i.val+k.val < 32 := by
  have hs : 32 < Usize.size := by simpa using (32#usize).hSize
  have hb : 4*i.val+k.val < 32 := by omega
  refine ⟨?_, hb⟩
  rw [Usize.wrapping_add_val_eq, word_offset i hi]
  apply Nat.mod_eq_of_lt
  simpa only [UScalar.size_UScalarTyUsize] using
    (show 4*i.val+k.val < Usize.size by omega)

#print axioms small_increment
#print axioms word_offset
#print axioms word_byte_offset
end AspisRefine.SamplerBounds
