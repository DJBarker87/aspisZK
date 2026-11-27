import AspisSecondFoldStep
import AspisWeightsScalarRefine

set_option maxHeartbeats 400000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe

/-- The coefficient constructor's literal quarter in the quartic field. -/
theorem second_quarter :
    algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 weights.QUARTER)) =
      (4 : QM31Exact)⁻¹ := by
  rw [weights_quarter_abs, map_inv₀, map_ofNat, map_inv₀, map_ofNat]

/-- All arithmetic of one coefficient iteration, including the unused circle
entries, is executed on canonical inputs. The line entries have exact quarter
and geometry scaling; no constructor correctness is a premise. -/
theorem second_coefficients_arithmetic (power rho : aspis_core.field.QM31)
    (a : Array aspis_core.field.M31 5#usize)
    (cp : CanonQM31 power) (cr : CanonQM31 rho)
    (ca : ∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp))) :
    ∃ r q q1 m q2 rz power',
      aspis_core.field.QM31.mul_m31 power weights.QUARTER = .ok r ∧
      aspis_core.field.QM31.mul_m31 r (a.val[1]'(by simp)) = .ok q ∧
      aspis_core.field.QM31.mul_m31 r (a.val[0]'(by simp)) = .ok q1 ∧
      aspis_core.field.M31.mul (a.val[0]'(by simp)) (a.val[1]'(by simp)) = .ok m ∧
      aspis_core.field.QM31.mul_m31 r m = .ok q2 ∧
      aspis_core.field.QM31.mul_m31 r (a.val[4]'(by simp)) = .ok rz ∧
      aspis_core.field.QM31.mul power rho = .ok power' ∧
      CanonQM31 r ∧ CanonQM31 rz ∧ CanonQM31 power' ∧
      absQM31 r = absQM31 power / 4 ∧
      absQM31 rz = absQM31 power / 4 *
        algebraMap M31Exact QM31Exact (absM31 (a.val[4]'(by simp))) ∧
      absQM31 power' = absQM31 power * absQM31 rho := by
  have cq : CanonM31 weights.QUARTER := weights_quarter_canon
  obtain ⟨r,hr,cr',er⟩ := qm31_mul_m31_refines power weights.QUARTER cp cq
  obtain ⟨q,hq,cq',eq⟩ := qm31_mul_m31_refines r _ cr' (ca 1)
  obtain ⟨q1,hq1,cq1,eq1⟩ := qm31_mul_m31_refines r _ cr' (ca 0)
  obtain ⟨m,hm,cm,em⟩ := m31_mul_refines _ _ (ca 0) (ca 1)
  obtain ⟨q2,hq2,cq2,eq2⟩ := qm31_mul_m31_refines r m cr' cm
  obtain ⟨rz,hrz,crz,erz⟩ := qm31_mul_m31_refines r _ cr' (ca 4)
  obtain ⟨power',hp,cp',ep⟩ := qm31_mul_refines power rho cp cr
  have maps : (algebraMap CM31Exact QM31Exact).comp (algebraMap M31Exact CM31Exact) =
      algebraMap M31Exact QM31Exact := Subsingleton.elim _ _
  have er' : absQM31 r = absQM31 power / 4 := by rw [er,second_quarter,div_eq_mul_inv]
  refine ⟨r,q,q1,m,q2,rz,power',hr,hq,hq1,hm,hq2,hrz,hp,cr',crz,cp',er',?_,ep⟩
  rw [erz,er']
  exact congrArg (fun z => absQM31 power / 4 * z) (RingHom.congr_fun maps _)

#print axioms second_quarter
#print axioms second_coefficients_arithmetic
end AspisRefine
