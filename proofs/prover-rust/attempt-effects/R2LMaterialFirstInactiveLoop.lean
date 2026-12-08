import R2LMaterialFirstInactive

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- The exact caller's finite scan, retaining reads after the sentinel changes. -/
theorem first_inactive_loop (platform : I1.PlatformWord64)
    (active : Aeneas.Std.Array Bool 1024#usize) (n : Nat) :
    ∀ (found row : Usize), row.val + n = 1024 →
    first_inactive_row_or_rows_loop 1024#usize active found row =
      firstInactive active n found row := by
  induction n with
  | zero =>
    intro found row hn
    have hnot : ¬row < 1024#usize := by change ¬row.val < 1024; omega
    unfold first_inactive_row_or_rows_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [first_inactive_body platform, if_neg hnot]
    simp only [bind_tc_eq, bind_ok, firstInactive]
  | succ n ih =>
    intro found row hn
    have hlt : row < 1024#usize := by change row.val < 1024; omega
    have hnext := advance_before_end row 1024#usize hlt
    unfold first_inactive_row_or_rows_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [first_inactive_body platform, if_pos hlt]
    simp only [firstInactive, bind_tc_eq, Aeneas.Std.bind_assoc]
    apply congrArg (fun k => Aeneas.Std.bind (Aeneas.Std.Array.index_usize active row) k)
    funext isActive
    simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    exact ih _ (Usize.wrapping_add row 1#usize) (by rw [hnext]; omega)

/-- Entire source scan starts with the 1024 sentinel and reads each row once. -/
theorem first_inactive (platform : I1.PlatformWord64)
    (active : Aeneas.Std.Array Bool 1024#usize) :
    first_inactive_row_or_rows active = firstInactive active 1024 1024#usize 0#usize := by
  unfold first_inactive_row_or_rows
  rw [trace_rows platform]
  simp only [bind_tc_eq, bind_ok]
  exact first_inactive_loop platform active 1024 1024#usize 0#usize (by simp)

#print axioms first_inactive_loop
#print axioms first_inactive
end PTOP.R2L.Material
end
