import AspisGeometryScalar

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

theorem geometry_usize_mask9 (u : Usize) : (u &&& 511#usize).val = u.val % 512 := by
  rw [UScalar.val_and]
  change u.val &&& (2^9-1) = u.val % 2^9
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- S1 :5210: count 9 is below both supported word widths. -/
theorem geometry_usize_shr9 (u : Usize) :
    (Usize.wrapping_shr u 9#u32).val = u.val / 512 := by
  have hb : 9 < UScalarTy.Usize.numBits := by
    have := System.Platform.le_numBits
    change 9 < System.Platform.numBits
    omega
  change (u.bv.ushiftRight (9 % UScalarTy.Usize.numBits)).toNat = _
  rw [Nat.mod_eq_of_lt hb, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rfl

#print axioms geometry_usize_mask9
#print axioms geometry_usize_shr9
end AspisRefine
