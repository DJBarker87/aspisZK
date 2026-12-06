import I3SuffixLowBit
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem suffix_bit_field (platform : I1.PlatformWord64) (remaining offset : U32) (assignment : Usize)
    (hr : remaining.val ≤ 9) (ho : offset.val < remaining.val) :
    absQM31 (suffixBitNative remaining offset assignment)=
      if (assignment.val/2^(remaining.val-1-offset.val))%2=0 then 0 else 1 := by
  let shift := U32.wrapping_sub (U32.wrapping_sub remaining 1#u32) offset
  have es : shift.val=remaining.val-1-offset.val := suffix_shift_value remaining offset ho
  have hs : shift.val < 10 := by rw [es]; omega
  have ev : ((Usize.wrapping_shr assignment shift) &&& 1#usize).val=
      (assignment.val/2^(remaining.val-1-offset.val))%2 := by
    simpa only [es] using usize_shift_lowbit_value platform assignment shift hs
  have hz : ((Usize.wrapping_shr assignment shift) &&& 1#usize)=0#usize ↔
      (assignment.val/2^(remaining.val-1-offset.val))%2=0 := by
    constructor
    · intro h
      have he := congrArg UScalar.val h
      simpa only [ev,show (0#usize).val=0 from rfl] using he
    · intro h
      apply UScalar.eq_of_val_eq
      rw [ev,h]
      rfl
  unfold suffixBitNative
  change absQM31 (if (Usize.wrapping_shr assignment shift) &&& 1#usize=0#usize then
    aspis_core.field.QM31.ZERO else aspis_core.field.QM31.ONE)=
      if (assignment.val/2^(remaining.val-1-offset.val))%2=0 then 0 else 1
  by_cases h : ((Usize.wrapping_shr assignment shift) &&& 1#usize)=0#usize
  · simp only [h,ite_true,absQM31_zero,if_pos (hz.mp h)]
  · have hn : (assignment.val/2^(remaining.val-1-offset.val))%2≠0 := by intro he; exact h (hz.mpr he)
    simp only [h,ite_false,absQM31_one,if_neg hn]

#print axioms suffix_bit_field
end I3
