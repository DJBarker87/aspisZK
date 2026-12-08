import R2LMaterialFillM31Loop

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false

theorem m31_inactive_step (sum : aspis_core.field.M31) (active : Bool)
    (row dependent : Usize) (values : Slice aspis_core.field.M31) :
    aspis_prover.state_only_hiding.inactive_m31_sum_except_step sum active row dependent values =
      tableStep aspis_core.field.M31.add sum active row dependent values := by
  unfold aspis_prover.state_only_hiding.inactive_m31_sum_except_step tableStep
  rfl

#print axioms m31_inactive_step
end PTOP.R2L.Material
end
