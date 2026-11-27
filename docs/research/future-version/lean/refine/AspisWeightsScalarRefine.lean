import AspisWeightsScalarUnroll
import AspisWeightsFiveFactorBridge

/-! Canonical-input arithmetic refinement of the pinned scalar_factor.
The companion unroll theorem states behaviour on the entire raw domain. -/
set_option autoImplicit false
noncomputable section
attribute [local irreducible] AspisR1.RoundPairing.quarter
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower

theorem weights_quarter_canon : CanonM31 aspis_r1_cost_probe.weights.QUARTER := by
  norm_num [CanonM31, aspis_r1_cost_probe.weights.QUARTER, P]

theorem weights_quarter_abs :
    absM31 aspis_r1_cost_probe.weights.QUARTER = (4 : M31Exact)⁻¹ := by
  have h4 : (4 : M31Exact) ≠ 0 := by decide
  have hv : absM31 aspis_r1_cost_probe.weights.QUARTER = (536870912 : M31Exact) := by
    unfold absM31 aspis_r1_cost_probe.weights.QUARTER
    rfl
  have hm : absM31 aspis_r1_cost_probe.weights.QUARTER * (4 : M31Exact) = 1 := by
    rw [hv]
    decide
  have h : absM31 aspis_r1_cost_probe.weights.QUARTER = (4 : M31Exact)⁻¹ := by
    calc
      _ = absM31 aspis_r1_cost_probe.weights.QUARTER * (4 * (4 : M31Exact)⁻¹) := by
        rw [mul_inv_cancel₀ h4, mul_one]
      _ = (absM31 aspis_r1_cost_probe.weights.QUARTER * 4) * (4 : M31Exact)⁻¹ := by ring
      _ = (4 : M31Exact)⁻¹ := by rw [hm, one_mul]
  exact h

theorem weights_quarter_map {E : Type} [Field E] (iota : M31Exact →+* E) :
    iota (absM31 aspis_r1_cost_probe.weights.QUARTER) =
      (AspisR1.RoundPairing.quarter : E) := by
  rw [weights_quarter_abs, map_inv₀, map_ofNat]
  unfold AspisR1.RoundPairing.quarter
  rfl

/-- The exact weighted four-entry contraction; inputs are arbitrary raw lower-field
representatives and canonical wide inputs, without any assumed powers-array or constructor equality. -/
theorem weights_scalar_factor_refines
    (f0 f1 f2 f3 : aspis_core.field.QM31)
    (p0 p1 p2 p3 : aspis_core.field.wide_exact.WideExact)
    (hp : ∀ x ∈ [p0,p1,p2,p3], CanonE x) :
    ∃ z, aspis_r1_cost_probe.weights.Weights.scalar_factor
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) = Result.ok z ∧
      CanonE z ∧ absE z = (AspisR1.RoundPairing.quarter : WideExact) *
        (absE p0 * algebraMap QM31Exact WideExact (absQM31 f0) +
         absE p3 * algebraMap QM31Exact WideExact (absQM31 f1) +
         absE p2 * algebraMap QM31Exact WideExact (absQM31 f2) +
         absE p1 * algebraMap QM31Exact WideExact (absQM31 f3)) := by
  obtain ⟨q0,hq0,cq0,eq0⟩ := wide_mul_qm31_refines p0 f0 (hp _ (by simp))
  obtain ⟨v0,hv0,cv0,ev0⟩ := wide_add_refines _ q0 e_zero_canon cq0
  obtain ⟨q1,hq1,cq1,eq1⟩ := wide_mul_qm31_refines p3 f1 (hp _ (by simp))
  obtain ⟨v1,hv1,cv1,ev1⟩ := wide_add_refines v0 q1 cv0 cq1
  obtain ⟨q2,hq2,cq2,eq2⟩ := wide_mul_qm31_refines p2 f2 (hp _ (by simp))
  obtain ⟨v2,hv2,cv2,ev2⟩ := wide_add_refines v1 q2 cv1 cq2
  obtain ⟨q3,hq3,cq3,eq3⟩ := wide_mul_qm31_refines p1 f3 (hp _ (by simp))
  obtain ⟨v3,hv3,cv3,ev3⟩ := wide_add_refines v2 q3 cv2 cq3
  obtain ⟨z,hz,cz,ez⟩ := wide_mul_m31_refines v3 aspis_r1_cost_probe.weights.QUARTER cv3
  refine ⟨z,?_,cz,?_⟩
  · rw [weights_scalar_factor_unroll]
    simp only [hq0,hv0,hq1,hv1,hq2,hv2,hq3,hv3,hz,bind_ok]
  · have he := weights_quarter_map
      ((algebraMap QM31Exact WideExact).comp
        ((algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact)))
    change algebraMap QM31Exact WideExact (algebraMap CM31Exact QM31Exact
      (algebraMap M31Exact CM31Exact (absM31 aspis_r1_cost_probe.weights.QUARTER))) =
        (AspisR1.RoundPairing.quarter : WideExact) at he
    rw [ez,ev3,ev2,ev1,ev0,eq0,eq1,eq2,eq3,absE_zero,he]
    ring

/-- Algebraic link to the scalarFactor already used by pointMle/circleMle. -/
theorem weights_scalar_value_at_powers {E : Type} [Field E] (a f0 f1 f2 f3 : E) :
    (AspisR1.RoundPairing.quarter : E) *
      (1*f0 + a^3*f1 + a^2*f2 + a*f3) =
      AspisWeightsFactors.scalarFactor a ![f0,f1,f2,f3] := by
  simp only [AspisWeightsFactors.scalarFactor, Fin.sum_univ_four]
  change (AspisR1.RoundPairing.quarter : E) *
    (1*f0 + a^3*f1 + a^2*f2 + a*f3) =
    AspisR1.RoundPairing.quarter * (f0*a^0 + f1*a^3 + f2*a^2 + f3*a^1)
  ring

#print axioms weights_quarter_canon
#print axioms weights_quarter_abs
#print axioms weights_quarter_map
#print axioms weights_scalar_factor_refines
#print axioms weights_scalar_value_at_powers
end AspisRefine
