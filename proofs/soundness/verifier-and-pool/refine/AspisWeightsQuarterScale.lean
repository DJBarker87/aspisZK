import AspisWeightsScalarArray

set_option autoImplicit false
attribute [local irreducible] AspisR1.RoundPairing.quarter
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower
attribute [local irreducible] absE absM31
noncomputable section

/-- The emitted terminal quarter-squared scale, with both arithmetic calls proved. -/
theorem weights_quarter_squared_refines (total : aspis_core.field.wide_exact.WideExact)
    (ht : CanonE total) :
    ∃ z, (do
        let q ← aspis_core.field.M31.mul weights.QUARTER weights.QUARTER
        aspis_core.field.wide_exact.WideExact.mul_m31 total q) = .ok z ∧
      CanonE z ∧ absE z = (AspisR1.RoundPairing.quarter : WideExact)^2 * absE total := by
  obtain ⟨q,hq,cq,eq⟩ := m31_mul_refines weights.QUARTER weights.QUARTER
    weights_quarter_canon weights_quarter_canon
  obtain ⟨z,hz,cz,ez⟩ := wide_mul_m31_refines total q ht
  have he := weights_quarter_map
    ((algebraMap QM31Exact WideExact).comp
      ((algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)))
  change algebraMap QM31Exact WideExact (algebraMap CM31Exact QM31Exact
    (algebraMap M31Exact CM31Exact (absM31 weights.QUARTER))) =
      (AspisR1.RoundPairing.quarter : WideExact) at he
  refine ⟨z,?_,cz,?_⟩
  · simp [hq,hz,Bind.bind]
  · rw [ez,eq]
    simp only [map_mul,he]
    ring

#print axioms weights_quarter_squared_refines
end
end AspisRefine
