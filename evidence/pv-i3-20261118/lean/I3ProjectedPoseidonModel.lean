import I3LeadingPairReadback
import I3InterpolatedFullReadback
import I3InterpolatedInternalReadback
import I3PreparedProductsReadback
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

def poseidonLowWeights (low : Nat → Polynomial QM31Exact) (k : Nat) : Polynomial QM31Exact :=
  match k with
  | 0 => low 0
  | 1 => low 1+low 9+low 10
  | _ => ∑ j ∈ Finset.range 7, low (j+2)

def poseidonPredictedPolynomial (p px low : Nat → Polynomial QM31Exact) (group k : Nat) : Polynomial QM31Exact :=
  match k with
  | 0 => leadingPairPackedPolynomial p px group
  | 1 => interpolatedFullPackedPolynomial p low group
  | _ => towerPackPolynomial
      (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0))
        (internalConstantPolynomial low 1)) (4*group)

def projectedPoseidonPolynomial (p ps px low : Nat → Polynomial QM31Exact)
    (block : Polynomial QM31Exact) (group : Nat) : Polynomial QM31Exact :=
  block*preparedProductsPolynomial (poseidonLowWeights low)
    (fun k => towerPackPolynomial ps (4*group)-poseidonPredictedPolynomial p px low group k)

theorem poseidonLowWeights_degree (low : Nat → Polynomial QM31Exact) (k : Nat)
    (hl : ∀ i, i < 16 → (low i).natDegree ≤ 1) : (poseidonLowWeights low k).natDegree ≤ 1 := by
  unfold poseidonLowWeights
  split
  · exact hl 0 (by decide)
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le (hl 1 (by decide)) (hl 9 (by decide)))) (hl 10 (by decide)))
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact hl (j+2) (by have := Finset.mem_range.mp hj; omega)

theorem poseidonPredictedPolynomial_degree (p px low : Nat → Polynomial QM31Exact) (group k : Nat)
    (hg : group < 4) (hp : ∀ i, i < 16 → (p i).natDegree ≤ 1)
    (hx : ∀ i, i < 16 → (px i).natDegree ≤ 1) (hl : ∀ i, i < 16 → (low i).natDegree ≤ 1) :
    (poseidonPredictedPolynomial p px low group k).natDegree ≤ 25 := by
  unfold poseidonPredictedPolynomial
  split
  · exact leadingPairPackedPolynomial_degree p px group hg hp hx
  · exact interpolatedFullPackedPolynomial_degree p low group hg hp hl
  · apply towerPackPolynomial_degree _ _ 25
    intro i hi
    exact interpolatedInternalModel_degree p low (4*group+i) (by omega) hp hl

theorem projectedPoseidonPolynomial_degree (p ps px low : Nat → Polynomial QM31Exact)
    (block : Polynomial QM31Exact) (group : Nat) (hg : group < 4)
    (hp : ∀ i, i < 16 → (p i).natDegree ≤ 1) (hs : ∀ i, i < 16 → (ps i).natDegree ≤ 10)
    (hx : ∀ i, i < 16 → (px i).natDegree ≤ 1) (hl : ∀ i, i < 16 → (low i).natDegree ≤ 1)
    (hb : block.natDegree ≤ 1) : (projectedPoseidonPolynomial p ps px low block group).natDegree ≤ 27 := by
  have ht : (towerPackPolynomial ps (4*group)).natDegree ≤ 10 := by
    apply towerPackPolynomial_degree
    intro i hi
    exact hs _ (by omega)
  have hd : ∀ k, k < 3 →
      (towerPackPolynomial ps (4*group)-poseidonPredictedPolynomial p px low group k).natDegree ≤ 25 := by
    intro k hk
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (ht.trans (by decide))
      (poseidonPredictedPolynomial_degree p px low group k hg hp hx hl))
  have hsum := preparedProductsPolynomial_degree (poseidonLowWeights low)
    (fun k => towerPackPolynomial ps (4*group)-poseidonPredictedPolynomial p px low group k) 1 25
    (fun k _ => poseidonLowWeights_degree low k hl) hd
  unfold projectedPoseidonPolynomial
  exact Polynomial.natDegree_mul_le.trans (by omega)

#print axioms poseidonLowWeights_degree
#print axioms poseidonPredictedPolynomial_degree
#print axioms projectedPoseidonPolynomial_degree
end I3
