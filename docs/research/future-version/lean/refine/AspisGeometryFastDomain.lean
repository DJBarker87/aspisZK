import AspisGeometryTables
import AspisGeometryIndices
import AspisGeometryModel

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder AspisV7ExactOneFoldDomains AspisV5FriBitReverse
open AspisWide.FinalEncoder

theorem geometry_fibre_exponent (u : Fin 262144) :
    storedInitialFibrePoint20 u =
      g ^ (1024 + 4096 * (reverseBits 18 u.val : Int)) := by
  rw [storedInitialFibrePoint20_eq_zpow]
  apply congrArg (fun e : Int => g ^ e)
  simp only [AspisV6EncoderDistance.initialCircleExponent,
    storedInitialNaturalIndex20_child_zero, reverseFin]
  push_cast
  ring

theorem geometry_table_value_raw (v : U32 × U32) :
    aspis_r1_cost_probe.fast_domain.table_value v = Result.ok (geometryRawCM v) := by
  rcases v with ⟨a,b⟩
  exact geometry_table_value a b

/-- Both factored tables compose to the model's unchanged stored circle
point. The only input precondition is the checked FibreIndex range. -/
theorem geometry_fibre_point_refines (u : aspis_core.r0.domain.FibreIndex)
    (hu : u.val < 262144) :
    ∃ p, aspis_r1_cost_probe.fast_domain.fibre_point u = Result.ok p ∧
      CanonM31 p.x ∧ CanonM31 p.y ∧
      absM31 p.x = exactCircleX (K := M31Exact) ⟨u.val,hu⟩ ∧
      absM31 p.y = exactCircleY (K := M31Exact) ⟨u.val,hu⟩ := by
  obtain ⟨a, ha, ca, ea⟩ := geometry_table_A_refines (u &&& 511#usize) (by
    rw [geometry_usize_mask9]; omega)
  obtain ⟨b, hb, cb, eb⟩ := geometry_table_B_refines (Usize.wrapping_shr u 9#u32) (by
    rw [geometry_usize_shr9]; omega)
  obtain ⟨z,hz,cz,ez⟩ := cm31_mul_refines (geometryRawCM a) (geometryRawCM b) ca cb
  have em : absCM31 z = circleCM (storedInitialFibrePoint20 ⟨u.val,hu⟩) := by
    rw [ez, ea, eb, geometry_usize_mask9, geometry_usize_shr9, ← circleCM_mul, ← zpow_add,
      geometry_fibre_exponent]
    apply congrArg (fun e : Int => circleCM (g ^ e))
    rw [geometry_reverse_split]
    push_cast
    ring
  refine ⟨⟨z.a,z.b⟩, ?_, cz.1, cz.2, ?_, ?_⟩
  · simp only [aspis_r1_cost_probe.fast_domain.fibre_point,
      aspis_core.r0.domain.FibreIndex.get, bind_ok, bind_lift,
      ha, hb, geometry_table_value_raw, hz]
  · have h := congrArg QuadraticAlgebra.re em
    simpa only [absCM31, circleCM, exactCircleX, geometry_base_map, X] using h
  · have h := congrArg QuadraticAlgebra.im em
    simpa only [absCM31, circleCM, exactCircleY, geometry_base_map] using h

/-- The emitted line node equals the existing stored line-domain node. -/
theorem geometry_line_node_refines (u : aspis_core.r0.domain.FibreIndex)
    (hu : u.val < 262144) :
    ∃ z, aspis_r1_cost_probe.fast_domain.line_node u = Result.ok z ∧
      CanonM31 z ∧ absM31 z = storedFirstLineX18 ⟨u.val,hu⟩ := by
  obtain ⟨p,hp,cx,cy,ex,ey⟩ := geometry_fibre_point_refines u hu
  obtain ⟨z,hz,cz,ez⟩ := geometry_line_arithmetic p.x cx
  refine ⟨z, ?_, cz, ?_⟩
  · simpa only [aspis_r1_cost_probe.fast_domain.line_node, hp, bind_ok] using hz
  · rw [ez, ex, model_line_node_formula]

#print axioms geometry_fibre_exponent
#print axioms geometry_table_value_raw
#print axioms geometry_fibre_point_refines
#print axioms geometry_line_node_refines
end AspisRefine
