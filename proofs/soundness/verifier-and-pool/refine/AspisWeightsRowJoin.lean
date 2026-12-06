import AspisWeightsMle
import AspisWeightsFactorEmbedding
import AspisWeightsOptimizedMle

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation AspisFuture.StageD
open AspisWeightsFactors
open scoped BigOperators
noncomputable section
local instance : NeZero (2 : WideExact) := ⟨AspisWeightsModel.selected_two_ne_zero⟩

def weightsDigitWeights {E : Type} [Field E] (r0 r1 r2 r3 r4 r5 : E) : Fin 3 → Fin 4 → E :=
  ![(fun m => eqw (RingHom.id E) [r0,r1] m.val),
    (fun m => eqw (RingHom.id E) [r2,r3] m.val),
    (fun m => eqw (RingHom.id E) [r4,r5] m.val)]

def weightsFiveMle {E : Type} [Field E] (a0 a1 : E) (f : Fin 5 → Fin 4 → E)
    (r0 r1 r2 r3 r4 r5 : E) : E :=
  scalarFactor a0 (f 0) * scalarFactor a1 (f 1) * ∏ d : Fin 3,
    ∑ m : Fin 4, weightsDigitWeights r0 r1 r2 r3 r4 r5 d m * f ⟨d.val+2,by omega⟩ m

/-- Generic contraction join; factor and digit identities are representation
preconditions, not an assumed MLE output. -/
theorem weights_row_contraction_join
    (self : weights.Weights) (k : Fin 5) (a0 a1 : WideExact)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize)
    (f : Fin 5 → Fin 4 → WideExact) (r0 r1 r2 r3 r4 r5 : WideExact)
    (hf : ∀ d m, algebraMap QM31Exact WideExact (weightsFactorAbs self.factors k d m) = f d m)
    (hd : ∀ d m, algebraMap QM31Exact WideExact (absQM31 (arrayAt (arrayAt digits d) m)) =
      weightsDigitWeights r0 r1 r2 r3 r4 r5 d m) :
    weightsRowContraction self a0 a1 digits k = weightsFiveMle a0 a1 f r0 r1 r2 r3 r4 r5 := by
  unfold weightsRowContraction weightsFiveMle
  simp_rw [hf]
  rw [map_prod]
  simp_rw [map_sum,map_mul,hd,hf]

variable {F : Type} [Field F]

theorem weights_five_expand (a0 a1 : F) (f : Fin 5 → Fin 4 → F)
    (r0 r1 r2 r3 r4 r5 : F) :
    weightsFiveMle a0 a1 f r0 r1 r2 r3 r4 r5 =
      scalarFactor a0 (f 0) * scalarFactor a1 (f 1) *
        (digitDot (RingHom.id F) r0 r1 (f 2) *
          digitDot (RingHom.id F) r2 r3 (f 3) *
          digitDot (RingHom.id F) r4 r5 (f 4)) := by
  unfold weightsFiveMle
  rw [Fin.prod_univ_three]
  rfl

theorem weights_five_point (a0 a1 : F) (p : Fin 10 → F)
    (r0 r1 r2 r3 r4 r5 : F) :
    weightsFiveMle a0 a1 (pointFactor p) r0 r1 r2 r3 r4 r5 =
      pointMle (RingHom.id F) a0 a1 p r0 r1 r2 r3 r4 r5 := by
  rw [weights_five_expand]
  unfold pointMle
  ring

theorem weights_circle_coeff_0 (x y : F) : weightsCircleCoeff x y 0 = circleFactor x y := rfl

theorem weights_circle_coeff_1 (x y : F) : weightsCircleCoeff x y 1 = lineFactor (AspisCircleTensorBinding.doubledFactor x 1) := rfl

theorem weights_circle_coeff_2 (x y : F) : weightsCircleCoeff x y 2 = lineFactor (AspisCircleTensorBinding.doubledFactor (AspisCircleTensorBinding.doubledFactor x 1) 2) := rfl

theorem weights_circle_coeff_3 (x y : F) : weightsCircleCoeff x y 3 = lineFactor (AspisCircleTensorBinding.doubledFactor (AspisCircleTensorBinding.doubledFactor (AspisCircleTensorBinding.doubledFactor x 1) 2) 2) := rfl

theorem weights_circle_coeff_4 (x y : F) : weightsCircleCoeff x y 4 = lineFactor (AspisCircleTensorBinding.doubledFactor (AspisCircleTensorBinding.doubledFactor (AspisCircleTensorBinding.doubledFactor (AspisCircleTensorBinding.doubledFactor x 1) 2) 2) 2) := rfl

theorem weights_five_circle (a0 a1 x y : F)
    (r0 r1 r2 r3 r4 r5 : F) :
    weightsFiveMle a0 a1 (weightsCircleCoeff x y) r0 r1 r2 r3 r4 r5 =
      circleMle (RingHom.id F) a0 a1 x y r0 r1 r2 r3 r4 r5 := by
  rw [weights_five_expand,weights_circle_coeff_0,weights_circle_coeff_1,weights_circle_coeff_2,weights_circle_coeff_3,weights_circle_coeff_4]
  unfold circleMle
  ring

#print axioms weights_row_contraction_join
#print axioms weights_five_expand
#print axioms weights_five_point
#print axioms weights_circle_coeff_0
#print axioms weights_circle_coeff_1
#print axioms weights_circle_coeff_2
#print axioms weights_circle_coeff_3
#print axioms weights_circle_coeff_4
#print axioms weights_five_circle
end
end AspisRefine
