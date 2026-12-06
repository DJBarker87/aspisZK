import GuardModelOwnChart
import GuardModelWidePair
import GuardSufficiencyCompensation

/-! Symbolic coordinate transport. Do not normalize powers of the quadratic
generator merely to identify a determinant in two coordinate presentations. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

theorem widePair_re (z : WideE) : widePair z 0 = z.re := rfl
theorem widePair_im (z : WideE) : widePair z 1 = z.im := rfl

theorem model_pair_det {Ch : Type} (c : Public Ch) :
    PTOP.GuardSufficiencyCompensation.determinant
      (widePair (c.gamma^27)) (widePair (c.gamma^28)) = gammaDet c := by
  unfold PTOP.GuardSufficiencyCompensation.determinant
  rw [widePair_re,widePair_im,widePair_im,widePair_re]
  rfl

theorem model_pair_det_nonzero {Ch : Type} (c : Public Ch) (passed : guard4 c) :
    PTOP.GuardSufficiencyCompensation.determinant
      (widePair (c.gamma^27)) (widePair (c.gamma^28)) ≠ 0 := by
  rw [model_pair_det]
  exact model_gamma_det c passed

#print axioms model_pair_det
#print axioms model_pair_det_nonzero
end PTOP.GuardModel
