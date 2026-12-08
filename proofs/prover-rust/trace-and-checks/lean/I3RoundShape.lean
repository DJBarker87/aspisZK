import I3SuffixWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem round_remaining_value (round : U32) (hr : round.val < 10) :
    (U32.wrapping_sub 9#u32 round).val=9-round.val := by
  rw [U32.wrapping_sub_val_eq,UScalar.size_def]
  simp only [show (9#u32).val=9 from rfl,show UScalarTy.U32.numBits=32 from rfl]
  change (9+(4294967296-round.val))%4294967296=9-round.val
  omega

theorem round_remaining_shape (round : U32) (hr : round.val < 10) :
    round.val+(U32.wrapping_sub 9#u32 round).val=9 := by
  rw [round_remaining_value round hr]
  omega

theorem round_assignment_bound (platform : I1.PlatformWord64) (round : U32) (hr : round.val < 10) :
    (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val ≤ 1024 := by
  have hs : (U32.wrapping_sub 9#u32 round).val ≤ 9 := by rw [round_remaining_value round hr]; omega
  change ((1#usize).bv <<< ((U32.wrapping_sub 9#u32 round).val%UScalarTy.Usize.numBits)).toNat ≤ 1024
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  have hbits := PlatformWord.usize_numBits_ge_32
  simp only [show (1#usize).bv.toNat=1 from rfl,one_mul]
  rw [Nat.mod_eq_of_lt (show (U32.wrapping_sub 9#u32 round).val < UScalarTy.Usize.numBits by omega)]
  exact (Nat.mod_le _ _).trans ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs).trans (by decide))

#print axioms round_remaining_shape
#print axioms round_assignment_bound
end I3
