import AspisPoolHashFrontierIter4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2

theorem pack_index4 (stride chunk pos : Usize)
    (hs : stride.val ≤ 8) (hc : chunk.val < 4) (hp : pos.val < 8) :
    (Usize.wrapping_add (Usize.wrapping_mul stride chunk) pos).val =
      stride.val*chunk.val+pos.val ∧ stride.val*chunk.val+pos.val < 32 := by
  have product := Nat.mul_le_mul hs (by omega : chunk.val ≤ 3)
  have size : 64 < UScalar.size .Usize := by simpa only [Usize.size,UScalar.size,UScalar.ofNatCore_val_eq] using (64#usize).hSize
  have mul : (Usize.wrapping_mul stride chunk).val = stride.val*chunk.val := by
    rw [Usize.wrapping_mul_val_eq,Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_,by omega⟩
  rw [Usize.wrapping_add_val_eq,mul,Nat.mod_eq_of_lt (by omega)]

theorem pack_ascii4 (word : U64) (shift : U32) :
    (UScalar.cast .U8 (U64.wrapping_shr word shift &&& (127#u64))).val < 128 := by
  have bound : (U64.wrapping_shr word shift).val &&& 127 ≤ 127 := Nat.and_le_right
  simp only [UScalar.cast_val_eq,UScalar.val_and,UScalar.ofNatCore_val_eq,UScalarTy.U8_numBits_eq]
  omega

#print axioms pack_index4
#print axioms pack_ascii4
end AspisRefine.PoolHash4
