import I3SuffixModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem u32_wrap_sub_bounded (a b : U32) (h : b.val ≤ a.val) :
    (U32.wrapping_sub a b).val=a.val-b.val := by
  have ha := a.bv.isLt
  have hb := b.bv.isLt
  rw [U32.wrapping_sub_val_eq,UScalar.size_def]
  change (a.val+(4294967296-b.val))%4294967296=a.val-b.val
  change a.val < 4294967296 at ha
  change b.val < 4294967296 at hb
  omega

theorem suffix_shift_value (remaining offset : U32) (ho : offset.val < remaining.val) :
    (U32.wrapping_sub (U32.wrapping_sub remaining 1#u32) offset).val=remaining.val-1-offset.val := by
  have hi : (U32.wrapping_sub remaining 1#u32).val=remaining.val-1 := by
    simpa only [show (1#u32).val=1 from rfl] using
      u32_wrap_sub_bounded remaining 1#u32 (by change 1 ≤ remaining.val; omega)
  have houter := u32_wrap_sub_bounded (U32.wrapping_sub remaining 1#u32) offset (by rw [hi]; omega)
  simpa only [hi] using houter

#print axioms suffix_shift_value
end I3
