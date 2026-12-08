import R2LMaterialLayoutStep

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Full step transport between the exact emitted scan bodies, for any cap. -/
theorem material_first_body_eq (cap : Usize) (active : Aeneas.Std.Array Bool 1024#usize)
    (found row : Usize) :
    aspis_prover.state_only_hiding.first_inactive_row_loop.body cap active found row =
      aspis_prover.state_only_entropy.first_inactive_row_or_rows_loop.body cap active found row := by
  unfold aspis_prover.state_only_hiding.first_inactive_row_loop.body
    aspis_prover.state_only_entropy.first_inactive_row_or_rows_loop.body
  simp only [material_first_step_eq]

theorem material_first_body (platform : I1.PlatformWord64)
    (active : Aeneas.Std.Array Bool 1024#usize) (found row : Usize) :
    aspis_prover.state_only_hiding.first_inactive_row_loop.body 1024#usize active found row =
      if row < 1024#usize then (do
        let isActive ← Aeneas.Std.Array.index_usize active row
        ok (ControlFlow.cont
          ((if found = 1024#usize then if isActive then found else row else found),
           Usize.wrapping_add row 1#usize)))
      else ok (ControlFlow.done found) := by
  rw [material_first_body_eq]
  exact first_inactive_body platform active found row

#print axioms material_first_body_eq
#print axioms material_first_body
end PTOP.R2L.Material
end
