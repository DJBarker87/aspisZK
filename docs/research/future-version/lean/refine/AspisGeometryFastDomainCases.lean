import AspisGeometryFastDomain

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- FibreIndex is erased to usize by the emission. Outside the constructor's
checked range, the high table lookup aborts; it cannot select a model point. -/
theorem geometry_fibre_point_out_of_range (u : aspis_core.r0.domain.FibreIndex)
    (hu : 262144 ≤ u.val) :
    aspis_r1_cost_probe.fast_domain.fibre_point u = Result.fail .arrayOutOfBounds := by
  obtain ⟨a,ha,ca,ea⟩ := geometry_table_A_refines (u &&& 511#usize) (by
    rw [geometry_usize_mask9]; omega)
  have hbad : Array.index_usize aspis_r1_cost_probe.fast_domain.TABLE_B
      (Usize.wrapping_shr u 9#u32) = Result.fail .arrayOutOfBounds := by
    have hl := Array.property aspis_r1_cost_probe.fast_domain.TABLE_B
    have hb : aspis_r1_cost_probe.fast_domain.TABLE_B.val.length ≤
        (Usize.wrapping_shr u 9#u32).val := by
      rw [geometry_usize_shr9]
      simp only [UScalar.ofNatCore_val_eq] at hl
      omega
    simp only [Array.index_usize, Array.getElem?_Usize_eq,
      List.getElem?_eq_none hb]
  simp only [aspis_r1_cost_probe.fast_domain.fibre_point,
    aspis_core.r0.domain.FibreIndex.get, bind_ok, bind_lift, ha,
    geometry_table_value_raw, hbad, bind_fail]

theorem geometry_line_node_out_of_range (u : aspis_core.r0.domain.FibreIndex)
    (hu : 262144 ≤ u.val) :
    aspis_r1_cost_probe.fast_domain.line_node u = Result.fail .arrayOutOfBounds := by
  simp only [aspis_r1_cost_probe.fast_domain.line_node,
    geometry_fibre_point_out_of_range u hu, bind_fail]

#print axioms geometry_fibre_point_out_of_range
#print axioms geometry_line_node_out_of_range
end AspisRefine
