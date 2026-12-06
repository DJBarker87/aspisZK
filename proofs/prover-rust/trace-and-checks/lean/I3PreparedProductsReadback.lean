import I3PreparedProductsLoop
import I3PreparedReconstruct
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase I3SumProducts
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

theorem qm31_prepared_products3 (left : ThreePrepared) (right : ThreeQ) (v : Nat → QM31Exact)
    (cr : ∀ q ∈ right.val, CanonQM31 q) (hp : ∀ k : Fin 3, PreparedQ left[k.val]! (v k.val))
    (out : aspis_core.field.QM31) (success : aspis_core.field.qm31_sum_products3_prepared left right=ok out) :
    CanonQM31 out ∧ absQM31 out=∑ k ∈ Finset.range 3, v k*absQM31 right[k]! := by
  unfold aspis_core.field.qm31_sum_products3_prepared at success
  obtain ⟨sums,hs,success⟩ := I1.bind_returns _ _ _ success
  have inv := prepared_products_loop left right v cr hp sums hs
  obtain ⟨co,eo⟩ := returned_total (extracted_qm31_from_karatsuba_channel_sums_corresponds sums) success
  exact ⟨co,eo.trans (prepared_raw_reconstruct v right sums 3 inv)⟩

def preparedProductsPolynomial (a b : Nat → Polynomial QM31Exact) : Polynomial QM31Exact :=
  ∑ k ∈ Finset.range 3, a k*b k

theorem preparedProductsPolynomial_degree (a b : Nat → Polynomial QM31Exact) (da db : Nat)
    (ha : ∀ k, k < 3 → (a k).natDegree ≤ da) (hb : ∀ k, k < 3 → (b k).natDegree ≤ db) :
    (preparedProductsPolynomial a b).natDegree ≤ da+db := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ha k (Finset.mem_range.mp hk)) (hb k (Finset.mem_range.mp hk)))

theorem qm31_prepared_products_polynomial (left : ThreePrepared) (right : ThreeQ)
    (a b : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (cr : ∀ q ∈ right.val, CanonQM31 q)
    (ha : ∀ k : Fin 3, PreparedQ left[k.val]! ((a k.val).eval x))
    (hb : ∀ k : Fin 3, (b k.val).eval x=absQM31 right[k.val]!)
    (out : aspis_core.field.QM31) (success : aspis_core.field.qm31_sum_products3_prepared left right=ok out) :
    CanonQM31 out ∧ absQM31 out=(preparedProductsPolynomial a b).eval x := by
  obtain ⟨co,eo⟩ := qm31_prepared_products3 left right (fun k => (a k).eval x) cr ha out success
  refine ⟨co,?_⟩
  rw [eo]
  simp only [preparedProductsPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hb ⟨k,Finset.mem_range.mp hk⟩]

#print axioms qm31_prepared_products3
#print axioms preparedProductsPolynomial_degree
#print axioms qm31_prepared_products_polynomial
end I3
