import R2LMaterialInactiveLoop

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- The first found row is retained; the 1024 sentinel is replaced only by an
inactive row. The generic row-count supplier supplies the source constant. -/
theorem first_inactive_step (platform : I1.PlatformWord64)
    (found row : Usize) (active : Bool) :
    first_inactive_row_step found row active =
      ok (if found = 1024#usize then if active then found else row else found) := by
  unfold first_inactive_row_step
  rw [trace_rows platform]
  simp only [bind_tc_eq, bind_ok]
  split_ifs <;> rfl

/-- Read every row even after a first inactive row is found. -/
def firstInactive (active : Aeneas.Std.Array Bool 1024#usize) :
    Nat → Usize → Usize → Result Usize
  | 0, found, _ => ok found
  | n+1, found, row => do
    let isActive ← Aeneas.Std.Array.index_usize active row
    firstInactive active n
      (if found = 1024#usize then if isActive then found else row else found)
      (Usize.wrapping_add row 1#usize)

/-- Source body specialized to its exact caller's cap, with all read failures. -/
theorem first_inactive_body (platform : I1.PlatformWord64)
    (active : Aeneas.Std.Array Bool 1024#usize) (found row : Usize) :
    first_inactive_row_or_rows_loop.body 1024#usize active found row =
      if row < 1024#usize then (do
        let isActive ← Aeneas.Std.Array.index_usize active row
        ok (ControlFlow.cont
          ((if found = 1024#usize then if isActive then found else row else found),
           Usize.wrapping_add row 1#usize)))
      else ok (ControlFlow.done found) := by
  unfold first_inactive_row_or_rows_loop.body
  split <;> simp only [first_inactive_step platform, bind_tc_eq, bind_ok, lift]

#print axioms first_inactive_step
#print axioms first_inactive_body
end PTOP.R2L.Material
end
