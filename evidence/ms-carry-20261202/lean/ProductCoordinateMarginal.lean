import AspisPrivacyCertificate55aP

/-! Abstract finite-carrier identities prevent concrete table enumeration. -/
set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.Mixture
open PTOP.Weighted55P
variable {C T B I : Type} [Fintype C] [Fintype T] [Fintype B] [Fintype I] [DecidableEq I]
attribute [local instance] Classical.propDecidable Classical.decEq

theorem pair_left (mu : C → ℚ) (nu : T → ℚ) (total : ∑ t, nu t = 1)
    (f : C → ℚ) :
    (∑ z : C × T, (mu z.1 * nu z.2) * f z.1) = ∑ c, mu c * f c := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  simp only [← Finset.sum_mul,← Finset.mul_sum,total,mul_one]

theorem pair_right (mu : C → ℚ) (nu : T → ℚ) (total : ∑ c, mu c = 1)
    (f : T → ℚ) :
    (∑ z : C × T, (mu z.1 * nu z.2) * f z.2) = ∑ t, nu t * f t := by
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,← Finset.mul_sum,← Finset.sum_mul,total,one_mul]

theorem product_coordinate [Nonempty B] (nu : I → B → ℚ)
    (total : ∀ i, ∑ b, nu i b = 1) (i : I) (value : B) :
    (∑ t : I → B, pw nu t * (if t i = value then 1 else 0)) = nu i value := by
  unfold pw
  rw [pi_marginal nu total i (fun b => if b = value then (1 : ℚ) else 0)]
  simp

end ManySpend.Mixture
end
#print axioms ManySpend.Mixture.pair_left
#print axioms ManySpend.Mixture.pair_right
#print axioms ManySpend.Mixture.product_coordinate
