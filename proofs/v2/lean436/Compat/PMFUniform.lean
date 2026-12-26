import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Compatibility shim for `PMF.uniformOfFintype`, which Mathlib deprecated and
aliased to `MeasureTheory.Measure.uniformOfFinset` (a `Measure`, not a `PMF`)
on 2026-10-04 between Lean v4.32.0 and Lean v4.36.0-rc2 (Mathlib `9d581dff`).
Placing the exact v4.32.0 `PMF` definition in `V2.ZK` keeps every imported
declaration statement in `ZK/*` and `P4`–`P7` byte-identical to `docs/v2-128/lean/`. -/

noncomputable section
namespace V2.ZK
open scoped ENNReal

def uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  ⟨fun _ => (Fintype.card α : ℝ≥0∞)⁻¹, by
    have hcard : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsum : (∑ _ : α, (Fintype.card α : ℝ≥0∞)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hcard htop]
    simpa [hsum] using hasSum_fintype (fun _ : α => (Fintype.card α : ℝ≥0∞)⁻¹)⟩

@[simp]
theorem uniformOfFintype_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformOfFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  rfl

theorem mem_support_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    a ∈ (uniformOfFintype α).support := by
  rw [PMF.mem_support_iff, uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

end V2.ZK
end
