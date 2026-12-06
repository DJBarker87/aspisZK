import AspisPrivacyCertificate63_67f

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate55gP
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Exact finite-law decomposition for a bounded signed test. Every ADDED
input below is local algebra; the conditioned bound is not asserted here. -/
theorem decondition_signed67 {C : Type} [Fintype C] (mu : C → ℚ) (Dc : C → Prop)
    (f : C → ℚ) (positive_added : 0 < ∑ c, if Dc c then mu c else 0) :
    (∑ c, mu c * f c) =
      (∑ c, if Dc c then mu c else 0) * (∑ c, condLaw55 mu Dc c * f c) +
      ∑ c, if Dc c then 0 else mu c * f c := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  unfold condLaw55
  by_cases inside_added : Dc c
  · simp only [if_pos inside_added,add_zero]
    field_simp
  · simp only [if_neg inside_added,zero_div,zero_mul,mul_zero,zero_add]

/-- A conditioned probability advantage charges the excluded key mass once
under the real unconditioned law. All ADDED hypotheses are explicit. -/
theorem decondition_advantage67 {C : Type} [Fintype C] (mu : C → ℚ) (Dc : C → Prop)
    (f : C → ℚ) (eps : ℚ) (nonneg_added : ∀ c, 0 ≤ mu c)
    (total_added : ∑ c, mu c = 1)
    (positive_added : 0 < ∑ c, if Dc c then mu c else 0)
    (bounded_added : ∀ c, |f c| ≤ 1) (eps_added : 0 ≤ eps)
    (conditioned_added : |∑ c, condLaw55 mu Dc c * f c| ≤ eps) :
    |∑ c, mu c * f c| ≤ eps + ∑ c, if Dc c then 0 else mu c := by
  let p : ℚ := ∑ c, if Dc c then mu c else 0
  let bad : ℚ := ∑ c, if Dc c then 0 else mu c
  have bad_nonneg : 0 ≤ bad := by
    change 0 ≤ ∑ c, if Dc c then 0 else mu c
    apply Finset.sum_nonneg
    intro c _
    split_ifs
    · exact le_rfl
    · exact nonneg_added c
  have split_added : p + bad = 1 := by
    rw [← total_added]
    dsimp [p,bad]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp
  have p_nonneg : 0 ≤ p := positive_added.le
  have p_bound : p ≤ 1 := by linarith
  have tail_bound : |∑ c, if Dc c then 0 else mu c * f c| ≤ bad := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro c _
    by_cases inside_added : Dc c
    · simp only [if_pos inside_added,abs_zero,le_refl]
    · simp only [if_neg inside_added,abs_mul,abs_of_nonneg (nonneg_added c)]
      exact (mul_le_mul_of_nonneg_left (bounded_added c) (nonneg_added c)).trans_eq (mul_one _)
  rw [decondition_signed67 mu Dc f positive_added]
  calc
    _ ≤ |p * (∑ c, condLaw55 mu Dc c * f c)| +
        |∑ c, if Dc c then 0 else mu c * f c| := abs_add_le _ _
    _ ≤ p * eps + bad := by
      rw [abs_mul,abs_of_nonneg p_nonneg]
      exact add_le_add (mul_le_mul_of_nonneg_left conditioned_added p_nonneg) tail_bound
    _ ≤ eps + bad := add_le_add
      ((mul_le_mul_of_nonneg_right p_bound eps_added).trans_eq (one_mul _)) (le_refl bad)

#print axioms decondition_signed67
#print axioms decondition_advantage67
end PTOP.AspisPrivacyCertificate62
