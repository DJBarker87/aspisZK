import AspisPrivacyCertificate63_69n

noncomputable section
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Pure finite reindexing, with arbitrary signed weights and test values. -/
theorem product_sum_swap69 {X C : Type} [Fintype X] [Fintype C]
    (wx : X → ℚ) (mu : C → ℚ) (f : X × C → ℚ) :
    (∑ x, wx x * ∑ c, mu c * f (x,c)) =
      ∑ c, mu c * ∑ x, wx x * f (x,c) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Exact signed experiment-minus-baseline reindexing. No probability,
positivity, normalization, boundedness or conditioned-bound premise. -/
theorem product_gap69 {X C : Type} [Fintype X] [Fintype C]
    (wx : X → ℚ) (mu : C → ℚ) (realTest baseline : X × C → ℚ) :
    (∑ x, wx x * ∑ c, mu c * realTest (x,c)) -
      (∑ pc : X × C, (wx pc.1 * mu pc.2) * baseline pc) =
    ∑ c, mu c * ((∑ x, wx x * realTest (x,c)) - (∑ x, wx x * baseline (x,c))) := by
  have baseline_added : (∑ pc : X × C, (wx pc.1 * mu pc.2) * baseline pc) =
      ∑ c, mu c * ∑ x, wx x * baseline (x,c) := by
    rw [Fintype.sum_prod_type]
    convert product_sum_swap69 wx mu baseline using 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [product_sum_swap69 wx mu realTest,baseline_added,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

#print axioms product_sum_swap69
#print axioms product_gap69
end PTOP.AspisPrivacyCertificate62
