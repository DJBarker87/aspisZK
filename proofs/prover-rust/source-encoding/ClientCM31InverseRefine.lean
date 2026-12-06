/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientCM31MulRefine
import ClientM31InverseRefine

namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase

/-- The existing model's norm detects nonzero CM31 values. -/
theorem cm31_norm_nonzero (x : aspis_core.field.CM31) (hn : absCM31 x ≠ 0) :
    absM31 x.a * absM31 x.a + absM31 x.b * absM31 x.b ≠ 0 := by
  have h : QuadraticAlgebra.norm (absCM31 x) ≠ 0 :=
    mt QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hn
  simpa [QuadraticAlgebra.norm_def, absCM31, pow_two] using h

/-- Pinned CM31 inverse succeeds off zero and refines the unchanged model.
At zero cm31_inv_zero_fails gives assertionFailure: a program abort and
rejection, soundness-safe in LF-2's accepted-run direction. This theorem
does not establish that arbitrary callers avoid abort. -/
theorem cm31_inv_refines (x : aspis_core.field.CM31)
    (hx : CanonCM31 x) (hn : absCM31 x ≠ 0) :
    ∃ z, aspis_core.field.CM31.inv x = Result.ok z ∧
      CanonCM31 z ∧ absCM31 z = (absCM31 x)⁻¹ := by
  obtain ⟨a2, ha2, ca2, ea2⟩ := m31_mul_refines x.a x.a hx.1 hx.1
  obtain ⟨b2, hb2, cb2, eb2⟩ := m31_mul_refines x.b x.b hx.2 hx.2
  obtain ⟨n, hnorm, cn, en⟩ := m31_add_refines a2 b2 ca2 cb2
  have hnon : absM31 n ≠ 0 := by
    rw [en, ea2, eb2]
    exact cm31_norm_nonzero x hn
  obtain ⟨ni, hni, cni, eni⟩ := m31_inv_refines n cn hnon
  obtain ⟨a, ha, ca, ea⟩ := m31_mul_refines x.a ni hx.1 cni
  obtain ⟨nb, hnb, cnb, enb⟩ := m31_neg_refines x.b hx.2
  obtain ⟨b, hb, cb, eb⟩ := m31_mul_refines nb ni cnb cni
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.CM31.inv, ha2, hb2, hnorm, hni, ha, hnb, hb, bind_ok]
  · ext <;> simp [absCM31, ea, eb, enb, eni, en, ea2, eb2,
      QuadraticAlgebra.inv_def, QuadraticAlgebra.norm_def, pow_two] <;> ring

/-- Canonical abstraction-zero is exactly the emitted ZERO representation. -/
theorem cm31_abs_zero_eq (x : aspis_core.field.CM31) (hx : CanonCM31 x)
    (hz : absCM31 x = 0) : x = aspis_core.field.CM31.ZERO := by
  have ha : absM31 x.a = absM31 aspis_core.field.M31.ZERO := by
    simpa [absCM31, absM31_zero] using congrArg QuadraticAlgebra.re hz
  have hb : absM31 x.b = absM31 aspis_core.field.M31.ZERO := by
    simpa [absCM31, absM31_zero] using congrArg QuadraticAlgebra.im hz
  have hea := absM31_injective_on x.a _ hx.1 m31_zero_canon ha
  have heb := absM31_injective_on x.b _ hx.2 m31_zero_canon hb
  cases x
  simp_all [aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]

/-- The complete canonical zero branch, phrased using abstraction zero. -/
theorem cm31_inv_abs_zero_fails (x : aspis_core.field.CM31) (hx : CanonCM31 x)
    (hz : absCM31 x = 0) :
    aspis_core.field.CM31.inv x = Result.fail .assertionFailure := by
  rw [cm31_abs_zero_eq x hx hz]
  exact cm31_inv_zero_fails

#print axioms cm31_norm_nonzero
#print axioms cm31_inv_refines
#print axioms cm31_abs_zero_eq
#print axioms cm31_inv_abs_zero_fails
end PVQM31
