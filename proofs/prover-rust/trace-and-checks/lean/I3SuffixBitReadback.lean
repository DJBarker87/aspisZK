import I3SuffixModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem suffix_bit_readback (remaining offset : U32) (assignment : Usize) (q : aspis_core.field.QM31)
    (success : (if Usize.wrapping_shr assignment (U32.wrapping_sub (U32.wrapping_sub remaining 1#u32) offset) &&& 1#usize=0#usize
      then ok aspis_core.field.QM31.ZERO else ok aspis_core.field.QM31.ONE)=ok q) :
    q=suffixBitNative remaining offset assignment := by
  unfold suffixBitNative
  split_ifs at success ⊢ <;> exact (Result.ok_injective success).symm

#print axioms suffix_bit_readback
end I3
