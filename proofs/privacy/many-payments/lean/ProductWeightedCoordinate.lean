import ProductCoordinateMarginal

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.Mixture
open PTOP.Weighted55P
variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [Nonempty B]
attribute [local instance] Classical.propDecidable Classical.decEq

theorem weighted_coordinate (mu : (I → B) → ℚ) (nu : I → B → ℚ)
    (product : ∀ c, mu c = pw nu c) (total : ∀ i, ∑ b, nu i b = 1)
    (i : I) (value : B) :
    (∑ c : I → B, mu c * (if c i = value then 1 else 0)) = nu i value := by
  calc
    _ = ∑ c : I → B, pw nu c * (if c i = value then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [product c]
    _ = _ := product_coordinate nu total i value

end ManySpend.Mixture
end
#print axioms ManySpend.Mixture.weighted_coordinate
