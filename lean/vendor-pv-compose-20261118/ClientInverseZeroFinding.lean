/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientM31Refine

/-! Round-2 inverse-domain finding. Only zero-sized arithmetic is reduced here;
no exponentiation chain or nonzero inverse execution is evaluated. -/
namespace PVQM31
open Aeneas Aeneas.Std ProverAspis

/-- The base inverse rejects zero before entering its addition chain. -/
theorem m31_inv_zero_fails :
    aspis_core.field.M31.inv aspis_core.field.M31.ZERO =
      Result.fail .assertionFailure := by
  simp [aspis_core.field.M31.inv, aspis_core.field.M31.ZERO, massert, bind_fail]

/-- Zero multiplication, used only to expose the inverse rejection path. -/
theorem m31_mul_zero_zero :
    aspis_core.field.M31.mul (0#u32) (0#u32) = Result.ok (0#u32) := by
  have hc : UScalar.cast .U64 (0#u32) = 0#u64 := by decide
  have hm : U64.wrapping_mul (0#u64) (0#u64) = 0#u64 := by decide
  have ha : (0#u64) &&& UScalar.cast .U64 aspis_core.field.P = 0#u64 := by unfold aspis_core.field.P; decide
  have hs : U64.wrapping_shr (0#u64) (31#u32) = 0#u64 := by decide
  have hp : U64.wrapping_add (0#u64) (0#u64) = 0#u64 := by decide
  have hb : UScalar.cast .U32 (0#u64) = 0#u32 := by decide
  have hg : ¬ (0#u32) ≥ aspis_core.field.P := by unfold aspis_core.field.P; decide
  simp only [aspis_core.field.M31.mul, bind_lift, hc, hm,
    aspis_core.field.reduce_u64, ha, hs, hp, hb, hg, ite_false, bind_ok]

/-- Canonical CM31 zero reaches the base inverse's assertion failure.
This refutes an unconditional successful inverse for canonical CM31 inputs. -/
theorem cm31_inv_zero_fails :
    aspis_core.field.CM31.inv aspis_core.field.CM31.ZERO =
      Result.fail .assertionFailure := by
  have hadd : aspis_core.field.M31.add (0#u32) (0#u32) = Result.ok (0#u32) := by
    have ha : U32.wrapping_add (0#u32) (0#u32) = 0#u32 := by decide
    have hg : ¬ (0#u32) ≥ aspis_core.field.P := by unfold aspis_core.field.P; decide
    simp only [aspis_core.field.M31.add, bind_lift, ha, hg, ite_false]
  simp only [aspis_core.field.CM31.inv, aspis_core.field.CM31.ZERO,
    m31_mul_zero_zero, bind_ok, hadd]
  have hi := m31_inv_zero_fails
  unfold aspis_core.field.M31.ZERO at hi
  rw [hi, bind_fail]

/-- Canonicality alone cannot guarantee successful CM31 inversion. -/
theorem cm31_inv_canonical_success_false :
    ¬ (∀ x : aspis_core.field.CM31, CanonCM31 x →
      ∃ z, aspis_core.field.CM31.inv x = Result.ok z ∧
        CanonCM31 z ∧ absCM31 z = (absCM31 x)⁻¹) := by
  intro h
  obtain ⟨z, hz, _⟩ := h _ cm31_zero_canon
  rw [cm31_inv_zero_fails] at hz
  exact fail_not_ok hz

/-- The optional extension inverse succeeds with `none` at zero. -/
theorem qm31_try_inv_zero_none :
    aspis_core.field.QM31.try_inv aspis_core.field.QM31.ZERO =
      Result.ok none := by
  simp [aspis_core.field.QM31.try_inv, aspis_core.field.QM31.is_zero,
    aspis_core.field.CM31.is_zero, aspis_core.field.M31.is_zero,
    aspis_core.field.QM31.ZERO]

/-- Canonicality alone cannot guarantee a `some` result from try_inv. -/
theorem qm31_try_inv_canonical_some_false :
    ¬ (∀ x : aspis_core.field.QM31, CanonQM31 x →
      ∃ z, aspis_core.field.QM31.try_inv x = Result.ok (some z)) := by
  intro h
  obtain ⟨z, hz⟩ := h _ qm31_zero_canon
  rw [qm31_try_inv_zero_none] at hz
  have hn := Result.ok_injective hz
  cases hn

#print axioms m31_inv_zero_fails
#print axioms m31_mul_zero_zero
#print axioms cm31_inv_zero_fails
#print axioms cm31_inv_canonical_success_false
#print axioms qm31_try_inv_zero_none
#print axioms qm31_try_inv_canonical_some_false
end PVQM31
