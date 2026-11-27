import TerminalMap42g
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] poseidonPredictedPolynomial projectedPoseidonPolynomial
variable (H : Polynomial QM31Exact →+* Polynomial QM31Exact)
variable (hC : ∀ a, H (C a) = C a)
include hC
theorem projectedPoseidonPolynomial_map42 (p ps px low : Nat → Polynomial QM31Exact)
    (block : Polynomial QM31Exact) (group : Nat) :
    H (projectedPoseidonPolynomial p ps px low block group) = projectedPoseidonPolynomial (fun i => H (p i)) (fun i => H (ps i)) (fun i => H (px i)) (fun i => H (low i)) (H block) group := by
  have ha : (fun k => H (poseidonLowWeights low k)) = poseidonLowWeights (fun i => H (low i)) :=
    funext (poseidonLowWeights_map42 H hC low)
  have hb : (fun k => H (towerPackPolynomial ps (4*group)-poseidonPredictedPolynomial p px low group k)) =
      (fun k => towerPackPolynomial (fun i => H (ps i)) (4*group) -
        poseidonPredictedPolynomial (fun i => H (p i)) (fun i => H (px i)) (fun i => H (low i)) group k) := by
    funext k
    rw [map_sub, towerPackPolynomial_map42 H hC, poseidonPredictedPolynomial_map42 H hC]
  unfold projectedPoseidonPolynomial
  rw [map_mul, preparedProductsPolynomial_map42 H hC, ha, hb]

#print axioms projectedPoseidonPolynomial_map42
end I3
