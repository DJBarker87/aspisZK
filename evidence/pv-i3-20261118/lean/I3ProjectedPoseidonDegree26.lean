import I3ProjectedPoseidonModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem poseidonLowWeights_degree_bound (low : Nat → Polynomial QM31Exact) (k d : Nat)
    (hl : ∀ i, i < 16 → (low i).natDegree ≤ d) : (poseidonLowWeights low k).natDegree ≤ d := by
  unfold poseidonLowWeights
  split
  · exact hl 0 (by decide)
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le (hl 1 (by decide)) (hl 9 (by decide)))) (hl 10 (by decide)))
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact hl (j+2) (by have := Finset.mem_range.mp hj; omega)

theorem projectedPoseidonPolynomial_degree26 (p ps px low : Nat → Polynomial QM31Exact)
    (block : Polynomial QM31Exact) (group dl db : Nat) (hg : group < 4) (disjoint : dl+db ≤ 1)
    (hp : ∀ i, i < 16 → (p i).natDegree ≤ 1) (hs : ∀ i, i < 16 → (ps i).natDegree ≤ 10)
    (hx : ∀ i, i < 16 → (px i).natDegree ≤ 1) (hl : ∀ i, i < 16 → (low i).natDegree ≤ dl)
    (hb : block.natDegree ≤ db) : (projectedPoseidonPolynomial p ps px low block group).natDegree ≤ 26 := by
  have ht : (towerPackPolynomial ps (4*group)).natDegree ≤ 10 := by
    apply towerPackPolynomial_degree
    intro i hi
    exact hs _ (by omega)
  have hsum := preparedProductsPolynomial_degree (poseidonLowWeights low)
    (fun k => towerPackPolynomial ps (4*group)-poseidonPredictedPolynomial p px low group k) dl 25
    (fun k _ => poseidonLowWeights_degree_bound low k dl hl) (by
      intro k hk
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (ht.trans (by decide))
        (poseidonPredictedPolynomial_degree p px low group k hg hp hx
          (fun i hi => (hl i hi).trans (by omega)))))
  unfold projectedPoseidonPolynomial
  exact Polynomial.natDegree_mul_le.trans (by omega)

#print axioms poseidonLowWeights_degree_bound
#print axioms projectedPoseidonPolynomial_degree26
end I3
