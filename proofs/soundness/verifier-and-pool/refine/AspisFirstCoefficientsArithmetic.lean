import AspisGeometryRange
import AspisQM31MulRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

noncomputable def firstBase (x : M31Exact) : QM31Exact :=
  algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact x)

theorem first_quarter_canonical : CanonM31 aspis_r1_cost_probe.weights.QUARTER := by
  unfold CanonM31 aspis_r1_cost_probe.weights.QUARTER
  change 536870912 < 2147483647
  decide

theorem first_quarter_value : firstBase (absM31 aspis_r1_cost_probe.weights.QUARTER) =
    (4 : QM31Exact)⁻¹ := by
  have h : (4 : M31Exact) * absM31 aspis_r1_cost_probe.weights.QUARTER = 1 := by
    unfold absM31 aspis_r1_cost_probe.weights.QUARTER
    change (4 : ZMod 2147483647) * (536870912 : ZMod 2147483647) = 1
    decide
  have hm : (4 : QM31Exact) * firstBase (absM31 aspis_r1_cost_probe.weights.QUARTER) = 1 := by
    simpa [firstBase, map_mul, map_ofNat] using congrArg firstBase h
  exact (inv_eq_of_mul_eq_one_right hm).symm

/-- The arithmetic segment of the emitted coefficients loop. All operands
are canonical; no coefficient equation is a premise. The loop join is separate. -/
theorem first_coefficients_arithmetic (rho power : aspis_core.field.QM31)
    (ix iy lz : aspis_core.field.M31) (cr : CanonQM31 rho) (cp : CanonQM31 power)
    (cx : CanonM31 ix) (cy : CanonM31 iy) (cz : CanonM31 lz) :
    ∃ r q q1 m q2 rz next,
      aspis_core.field.QM31.mul_m31 power aspis_r1_cost_probe.weights.QUARTER = Result.ok r ∧
      aspis_core.field.QM31.mul_m31 r iy = Result.ok q ∧
      aspis_core.field.QM31.mul_m31 r ix = Result.ok q1 ∧
      aspis_core.field.M31.mul ix iy = Result.ok m ∧
      aspis_core.field.QM31.mul_m31 r m = Result.ok q2 ∧
      aspis_core.field.QM31.mul_m31 r lz = Result.ok rz ∧
      aspis_core.field.QM31.mul power rho = Result.ok next ∧
      CanonQM31 r ∧ CanonQM31 q ∧ CanonQM31 q1 ∧ CanonQM31 q2 ∧
      CanonQM31 rz ∧ CanonQM31 next ∧
      absQM31 r = absQM31 power / 4 ∧
      absQM31 q = absQM31 power / 4 * firstBase (absM31 iy) ∧
      absQM31 q1 = absQM31 power / 4 * firstBase (absM31 ix) ∧
      absQM31 q2 = absQM31 power / 4 * firstBase (absM31 ix * absM31 iy) ∧
      absQM31 rz = absQM31 power / 4 * firstBase (absM31 lz) ∧
      absQM31 next = absQM31 power * absQM31 rho := by
  obtain ⟨r,hr,ccr,er⟩ := qm31_mul_m31_refines power _ cp first_quarter_canonical
  obtain ⟨q,hq,ccq,eq⟩ := qm31_mul_m31_refines r iy ccr cy
  obtain ⟨q1,hq1,ccq1,eq1⟩ := qm31_mul_m31_refines r ix ccr cx
  obtain ⟨m,hm,cm,em⟩ := m31_mul_refines ix iy cx cy
  obtain ⟨q2,hq2,ccq2,eq2⟩ := qm31_mul_m31_refines r m ccr cm
  obtain ⟨rz,hrz,ccrz,erz⟩ := qm31_mul_m31_refines r lz ccr cz
  obtain ⟨next,hn,cn,en⟩ := qm31_mul_refines power rho cp cr
  have er' : absQM31 r = absQM31 power / 4 := by
    change absQM31 r = absQM31 power * (4 : QM31Exact)⁻¹
    change absQM31 r = absQM31 power * firstBase (absM31 aspis_r1_cost_probe.weights.QUARTER) at er
    rwa [first_quarter_value] at er
  exact ⟨r,q,q1,m,q2,rz,next,hr,hq,hq1,hm,hq2,hrz,hn,
    ccr,ccq,ccq1,ccq2,ccrz,cn,er',by simpa only [er', firstBase] using eq,
    by simpa only [er', firstBase] using eq1,by simpa only [er',em,firstBase] using eq2,
    by simpa only [er', firstBase] using erz,en⟩

#print axioms first_quarter_canonical
#print axioms first_quarter_value
#print axioms first_coefficients_arithmetic
end AspisRefine
