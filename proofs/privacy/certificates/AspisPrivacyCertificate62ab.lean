import AspisPrivacyCertificate62aa
import Mathlib.Tactic.Ring

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A uniform position-tape law is the product of its uniform cells. -/
theorem uniform_product62 {I B : Type} [Fintype I] [Fintype B] :
    (∏ _i : I, (1 / (Fintype.card B : ℚ))) =
      1 / (Fintype.card (I → B) : ℚ) := by
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow,one_div_pow]

/-- Exact joint-coordinate experiment reindexing. ADDED `prod_added` is the
coin law's product identity; no atom bound is needed for this identity. -/
theorem sum_joint_uniform62 {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    (mu : (J → B) → ℚ) (nu : J → B → ℚ)
    (prod_added : ∀ c, mu c = ∏ j, nu j (c j))
    (E : (J → B) → (I → B) → Prop) :
    (∑ c : J → B, mu c * ∑ t : I → B,
      if E c t then 1 / (Fintype.card (I → B) : ℚ) else 0) =
      ∑ u : (I ⊕ J) → B,
        if E (fun j => u (.inr j)) (fun i => u (.inl i)) then
          ∏ a : I ⊕ J, Sum.elim (fun _ _ => 1 / (Fintype.card B : ℚ)) nu a (u a) else 0 := by
  rw [sum_joint_product62 (fun (_ : I) (_ : B) => 1 / (Fintype.card B : ℚ)) nu (fun t c => E c t)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [prod_added,uniform_product62]
  split_ifs
  · exact mul_comm _ _
  · exact mul_zero _

#print axioms uniform_product62
#print axioms sum_joint_uniform62
end PTOP.AspisPrivacyCertificate62
