import I3SuffixBitWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem usize_shift_lowbit_value (platform : I1.PlatformWord64) (a : Usize) (shift : U32) (hs : shift.val < 10) :
    ((Usize.wrapping_shr a shift) &&& 1#usize).val=(a.val/2^shift.val)%2 := by
  have hm : shift.val%UScalarTy.Usize.numBits=shift.val := by
    rw [show UScalarTy.Usize.numBits=64 from platform]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UScalar.val_and]
  simp only [show (1#usize).val=1 from rfl,Nat.and_one_is_mod]
  congr 1
  change (a.bv >>> (shift.val%UScalarTy.Usize.numBits)).toNat=a.val/2^shift.val
  rw [BitVec.toNat_ushiftRight,hm,Nat.shiftRight_eq_div_pow]
  rfl

#print axioms usize_shift_lowbit_value
end I3
