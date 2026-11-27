import AspisMerkleLevelBody

/-! Scalar projections used by every merged-level step. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

theorem parent_index_val (index : U32) :
    (U32.wrapping_shr index 1#u32).val = index.val / 2 := by
  change (index.bv >>> (1 : Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem index_even (index : U32) :
    index &&& 1#u32 = 0#u32 ↔ index.val % 2 = 0 := by
  have he : index &&& 1#u32 = 0#u32 ↔ (index &&& 1#u32).val = 0 :=
    ⟨congrArg UScalar.val, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  rw [he, UScalar.val_and]
  change index.val &&& (2^1-1) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]

#print axioms parent_index_val
#print axioms index_even
end AspisRefine.Merkle
