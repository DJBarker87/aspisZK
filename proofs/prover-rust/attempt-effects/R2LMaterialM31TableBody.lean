import R2LMaterialM31TableStep

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Complete source body including both index failures and field addition. -/
theorem m31_inactive_body (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.M31) (active : Aeneas.Std.Array Bool 1024#usize)
    (dependent row : Usize) (sum : aspis_core.field.M31) :
    inactive_m31_sum_except_loop.body values active dependent sum row =
      if row < 1024#usize then (do
        let isActive ← Aeneas.Std.Array.index_usize active row
        let next ← tableStep aspis_core.field.M31.add sum isActive row dependent values
        ok (ControlFlow.cont (next, Usize.wrapping_add row 1#usize)))
      else ok (ControlFlow.done sum) := by
  unfold inactive_m31_sum_except_loop.body
  rw [trace_rows platform]
  simp only [bind_tc_eq, bind_ok, m31_inactive_step, lift]

#print axioms m31_inactive_body
end PTOP.R2L.Material
end
