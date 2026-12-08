import R2LMaterialLayoutBody

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem material_first_loop_eq (cap : Usize) (active : Aeneas.Std.Array Bool 1024#usize)
    (found row : Usize) :
    aspis_prover.state_only_hiding.first_inactive_row_loop cap active found row =
      aspis_prover.state_only_entropy.first_inactive_row_or_rows_loop cap active found row := by
  unfold aspis_prover.state_only_hiding.first_inactive_row_loop
    aspis_prover.state_only_entropy.first_inactive_row_or_rows_loop
  simp only [material_first_body_eq]

theorem material_first_loop (platform : I1.PlatformWord64)
    (active : Aeneas.Std.Array Bool 1024#usize) (n : Nat) (found row : Usize)
    (hn : row.val + n = 1024) :
    aspis_prover.state_only_hiding.first_inactive_row_loop 1024#usize active found row =
      firstInactive active n found row := by
  rw [material_first_loop_eq]
  exact first_inactive_loop platform active n found row hn

/-- Exact source entry, including Option.expect when no inactive row exists.
No assumption excludes that case or guarantees the checked scan succeeds. -/
def materialFirst (active : Aeneas.Std.Array Bool 1024#usize) : Result Usize := do
  let found ← firstInactive active 1024 1024#usize 0#usize
  let candidate ← if found = 1024#usize then ok none else ok (some found)
  core.option.Option.expect candidate (toStr "generated layout has an inactive row")

theorem material_first (platform : I1.PlatformWord64)
    (active : Aeneas.Std.Array Bool 1024#usize) :
    aspis_prover.state_only_hiding.first_inactive_row active = materialFirst active := by
  unfold aspis_prover.state_only_hiding.first_inactive_row materialFirst
  simp only [trace_rows platform, bind_tc_eq, bind_ok,
    material_first_loop platform active 1024 1024#usize 0#usize (by simp)]

#print axioms material_first_loop_eq
#print axioms material_first_loop
#print axioms material_first
end PTOP.R2L.Material
end
