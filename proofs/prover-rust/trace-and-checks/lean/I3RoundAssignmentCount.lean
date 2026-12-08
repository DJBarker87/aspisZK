import I3RoundShape
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem round_assignment_count (platform : I1.PlatformWord64) (round : U32) (hr : round.val < 10) :
    (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val=2^(9-round.val) := by
  have hs : 9-round.val ≤ 9 := by omega
  have hp : 2^(9-round.val) ≤ (512 : Nat) :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs).trans (by decide)
  change ((1#usize).bv <<< ((U32.wrapping_sub 9#u32 round).val%UScalarTy.Usize.numBits)).toNat=2^(9-round.val)
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  have hbits := PlatformWord.usize_numBits_ge_32
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := PlatformWord.two_pow_32_le_two_pow_usize_numBits
  simp only [show (1#usize).bv.toNat=1 from rfl,one_mul,round_remaining_value round hr]
  rw [Nat.mod_eq_of_lt (show 9-round.val < UScalarTy.Usize.numBits by omega)]
  exact Nat.mod_eq_of_lt (show 2^(9-round.val) < 2^UScalarTy.Usize.numBits by omega)

#print axioms round_assignment_count
end I3
