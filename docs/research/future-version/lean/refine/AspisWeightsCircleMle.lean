import AspisWeightsCircleShape

/-! Factored MLE of the unchanged selected circle model. -/
set_option autoImplicit false
noncomputable section
namespace AspisWeightsFactors
open AspisFuture.StageD AspisR1.RoundPairing AspisCircleTensorBinding
variable {K E : Type} [Field K] [Field E] [NeZero (2 : E)]

def circleMle (iota : K →+* E) (alpha0 alpha1 x y : E)
    (r0 r1 r2 r3 r4 r5 : K) : E :=
  let x0 := doubledFactor x 1
  let x1 := doubledFactor x0 2
  let x2 := doubledFactor x1 2
  let x3 := doubledFactor x2 2
  scalarFactor alpha0 (circleFactor x y) * scalarFactor alpha1 (lineFactor x0) *
    digitDot iota r0 r1 (lineFactor x1) *
    digitDot iota r2 r3 (lineFactor x2) *
    digitDot iota r4 r5 (lineFactor x3)

theorem fold_circle_eq_circleMle (iota : K →+* E) (alpha0 alpha1 x y : E)
    (r0 r1 r2 r3 r4 r5 : K) :
    foldAll iota [r0, r1, r2, r3, r4, r5]
      (AspisAcceptance.natVec
        (dualFold (n := 64) alpha1
          (dualFold (n := 256) alpha0
            (fun j : Fin 1024 => AspisR1.SelectedCircleWeightModel.circleWeight x y j.val)))) 0 =
      circleMle iota alpha0 alpha1 x y r0 r1 r2 r3 r4 r5 := by
  let x0 := doubledFactor x 1
  let x1 := doubledFactor x0 2
  let x2 := doubledFactor x1 2
  let x3 := doubledFactor x2 2
  have hshape : (fun j : Fin 1024 => AspisR1.SelectedCircleWeightModel.circleWeight x y j.val) =
      fun j => tensor [circleFactor x y, lineFactor x0, lineFactor x1,
        lineFactor x2, lineFactor x3] j.val := by
    funext j
    simpa only [circleFactors, lineFactors] using circleWeight_eq_tensor x y j
  rw [hshape]
  have h := five_factor_model iota alpha0 alpha1 (circleFactor x y) (lineFactor x0)
    [(r0, r1, lineFactor x1), (r2, r3, lineFactor x2),
      (r4, r5, lineFactor x3)] (by simp)
  simpa only [challenges, factors, List.map_cons, List.map_nil, productDigits,
    circleMle, mul_one, mul_assoc] using h

#print axioms fold_circle_eq_circleMle
end AspisWeightsFactors
