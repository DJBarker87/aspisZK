import R2LMaterialTableBody

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- All-outcome loop refinement under the exact decreasing row invariant.
No slice length, field-value canonicality or reached-success premise is used. -/
theorem material_inactive_loop (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.QM31) (active : Aeneas.Std.Array Bool 1024#usize)
    (dependent : Usize) (n : Nat) :
    ∀ (sum : aspis_core.field.QM31) (row : Usize), row.val + n = 1024 →
    inactive_qm31_sum_except_loop values active dependent sum row =
      tableSum aspis_core.field.QM31.add values active dependent n sum row := by
  induction n with
  | zero =>
    intro sum row hn
    have hnot : ¬row < 1024#usize := by change ¬row.val < 1024; omega
    unfold inactive_qm31_sum_except_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [material_inactive_body platform, if_neg hnot]
    simp only [bind_tc_eq, bind_ok, tableSum]
  | succ n ih =>
    intro sum row hn
    have hlt : row < 1024#usize := by change row.val < 1024; omega
    have hnext := advance_before_end row 1024#usize hlt
    unfold inactive_qm31_sum_except_loop
    rw [loop]
    simp only [uncurry_apply_pair]
    rw [material_inactive_body platform, if_pos hlt]
    simp only [tableSum, bind_tc_eq, Aeneas.Std.bind_assoc]
    apply congrArg (fun k => Aeneas.Std.bind (Aeneas.Std.Array.index_usize active row) k)
    funext isActive
    apply congrArg (fun k => Aeneas.Std.bind
      (tableStep aspis_core.field.QM31.add sum isActive row dependent values) k)
    funext next
    simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    exact ih next (Usize.wrapping_add row 1#usize) (by rw [hnext]; omega)

/-- Entire emitted inactive sum, including conditional value reads
and any arithmetic failure. This is a finite operational equation. -/
theorem material_inactive_sum (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.QM31) (active : Aeneas.Std.Array Bool 1024#usize)
    (dependent : Usize) :
    inactive_qm31_sum_except values active dependent =
      tableSum aspis_core.field.QM31.add values active dependent 1024 aspis_core.field.QM31.ZERO 0#usize := by
  exact material_inactive_loop platform values active dependent 1024 aspis_core.field.QM31.ZERO
    0#usize (by simp)

#print axioms material_inactive_loop
#print axioms material_inactive_sum
end PTOP.R2L.Material
end
