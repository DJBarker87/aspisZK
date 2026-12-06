import I3EndpointReadback
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem copy_low_bit_value (word : U64) :
    (UScalar.cast .U32 (word &&& 1#u64)).val≤1 := by
  have bound : (word &&& 1#u64).val≤1 := by rw [UScalar.val_and]; exact Nat.and_le_right
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  omega

theorem copy_low_bit_canonical (word : U64) : CanonM31 (UScalar.cast .U32 (word &&& 1#u64)) := by
  have h := copy_low_bit_value word
  change (UScalar.cast .U32 (word &&& 1#u64)).val<2147483647
  omega

theorem copy_one_minus_low_bit_canonical (word : U64) :
    CanonM31 (U32.wrapping_sub 1#u32 (UScalar.cast .U32 (word &&& 1#u64))) := by
  have h := copy_low_bit_value word
  change (U32.wrapping_sub 1#u32 (UScalar.cast .U32 (word &&& 1#u64))).val<2147483647
  rw [U32.wrapping_sub_val_eq]
  simp only [show (1#u32).val=1 from rfl,UScalar.size_def,UScalarTy.numBits]
  omega

#print axioms copy_low_bit_value
#print axioms copy_low_bit_canonical
#print axioms copy_one_minus_low_bit_canonical
end I3
