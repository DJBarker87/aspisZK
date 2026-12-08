import R2LMaterialMaskNew

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The two selected emitted sentinel steps have exactly the same computation,
including the source row-count call; this equality justifies supplier reuse. -/
theorem material_first_step_eq (found row : Usize) (active : Bool) :
    aspis_prover.state_only_hiding.first_inactive_row_step found row active =
      aspis_prover.state_only_entropy.first_inactive_row_step found row active := by
  unfold aspis_prover.state_only_hiding.first_inactive_row_step
    aspis_prover.state_only_entropy.first_inactive_row_step
  rfl

theorem material_first_step (platform : I1.PlatformWord64) (found row : Usize) (active : Bool) :
    aspis_prover.state_only_hiding.first_inactive_row_step found row active =
      ok (if found = 1024#usize then if active then found else row else found) := by
  rw [material_first_step_eq]
  exact first_inactive_step platform found row active

#print axioms material_first_step_eq
#print axioms material_first_step
end PTOP.R2L.Material
end
