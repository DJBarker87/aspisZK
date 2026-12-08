import R2LMaterialM31TableLoop

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Complete balancing operation. Shape errors preserve the original table;
invalid dependent indices remain checked reads/updates, not excluded inputs. -/
def balanceM31Table (values : Slice aspis_core.field.M31) (dependent : Usize)
    (active : Aeneas.Std.Array Bool 1024#usize) :
    Result ((core.result.Result Unit StateOnlyMaskBuildError) × Slice aspis_core.field.M31) :=
  if Slice.len values != 1024#usize then ok (.Err .TraceShape, values) else do
    let isActive ← Aeneas.Std.Array.index_usize active dependent
    if isActive then ok (.Err .TraceShape, values) else do
      let sum ← tableSum aspis_core.field.M31.add values active dependent 1024
        aspis_core.field.M31.ZERO 0#usize
      let replacement ← aspis_core.field.M31.sub aspis_core.field.M31.ZERO sum
      let updated ← Slice.update values dependent replacement
      ok (.Ok (), updated)

theorem balance_m31 (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.M31) (dependent : Usize)
    (active : Aeneas.Std.Array Bool 1024#usize) :
    balance_m31_copy_inactive values dependent active = balanceM31Table values dependent active := by
  unfold balance_m31_copy_inactive balanceM31Table
  simp only [trace_rows platform, m31_inactive_sum platform, bind_tc_eq, bind_ok]

#print axioms balance_m31
end PTOP.R2L.Material
end
