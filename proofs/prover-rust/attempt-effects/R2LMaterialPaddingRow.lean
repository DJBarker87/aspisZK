import R2LMaterialMaskQM31

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false

/-- Active and dependent rows consume no sampler word and return zero. Only
other inactive rows invoke the complete finite QM31 sampler. -/
theorem padding_row {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) (row dependent : Usize) (active : Bool) :
    sample_mask_h1_padding_row dg self row active dependent =
      if active then ok (core.result.Result.Ok aspis_core.field.QM31.ZERO, self) else
      if row != dependent then maskSampleQM31 dg self else
        ok (core.result.Result.Ok aspis_core.field.QM31.ZERO, self) := by
  unfold sample_mask_h1_padding_row
  simp only [mask_qm31]

#print axioms padding_row
end PTOP.R2L.Material
end
