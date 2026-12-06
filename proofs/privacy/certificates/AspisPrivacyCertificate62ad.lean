import AspisPrivacyCertificate62ab

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The complete table/coin/tape experiment equals the shared-table mean
of the joint product experiment. ADDED `prod_added` is the sole premise. -/
theorem table_joint_product62 {X I J B : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype B]
    (mu : (J → B) → ℚ) (nu : J → B → ℚ)
    (prod_added : ∀ c, mu c = ∏ j, nu j (c j))
    (E : X → (J → B) → (I → B) → Prop) :
    (∑ x : X, (1 / (Fintype.card X : ℚ)) *
      ∑ c : J → B, mu c * ∑ t : I → B,
        if E x c t then 1 / (Fintype.card (I → B) : ℚ) else 0) =
      (∑ x : X, ∑ u : (I ⊕ J) → B,
        if E x (fun j => u (.inr j)) (fun i => u (.inl i)) then
          ∏ a : I ⊕ J, Sum.elim (fun _ _ => 1 / (Fintype.card B : ℚ)) nu a (u a) else 0) /
        (Fintype.card X : ℚ) := by
  simp_rw [sum_joint_uniform62 mu nu prod_added]
  conv_rhs => rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [one_div,mul_comm]

#print axioms table_joint_product62
end PTOP.AspisPrivacyCertificate62
