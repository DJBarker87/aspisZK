import I3ProjectedCellGeneric
import I3ProjectedPoseidonModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem projected_predicted_join (p px low : Nat → Polynomial QM31Exact) (group : Nat) :
    projectedPredictedGeneric
      (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0)) (internalConstantPolynomial low 1))
      (leadingPairPackedPolynomial p px) (interpolatedFullPackedPolynomial p low) group=
      poseidonPredictedPolynomial p px low group := by
  unfold projectedPredictedGeneric poseidonPredictedPolynomial
  rfl

theorem projected_residual_join (p ps px low : Nat → Polynomial QM31Exact) (block : Polynomial QM31Exact) (group : Nat) :
    projectedResidualPolynomial ps
      (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0)) (internalConstantPolynomial low 1))
      (leadingPairPackedPolynomial p px) (interpolatedFullPackedPolynomial p low) (poseidonLowWeights low) block group=
      projectedPoseidonPolynomial p ps px low block group := by
  unfold projectedResidualPolynomial projectedPoseidonPolynomial
  rw [projected_predicted_join]

#print axioms projected_predicted_join
#print axioms projected_residual_join
end I3
