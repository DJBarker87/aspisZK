import AspisWeightsPointShape

/-! Factored MLE of the unchanged model point row; no emitted-code claim. -/
set_option autoImplicit false
noncomputable section
namespace AspisWeightsFactors
open AspisFuture.StageD AspisR1.RoundPairing
variable {K E : Type} [Field K] [Field E]

def pointMle (iota : K →+* E) (alpha0 alpha1 : E) (p : Fin 10 → E)
    (r0 r1 r2 r3 r4 r5 : K) : E :=
  scalarFactor alpha0 (pointFactor p 0) * scalarFactor alpha1 (pointFactor p 1) *
    digitDot iota r0 r1 (pointFactor p 2) *
    digitDot iota r2 r3 (pointFactor p 3) *
    digitDot iota r4 r5 (pointFactor p 4)

theorem fold_point_eq_pointMle (iota : K →+* E) (alpha0 alpha1 : E)
    (p : Fin 10 → E) (r0 r1 r2 r3 r4 r5 : K) :
    foldAll iota [r0, r1, r2, r3, r4, r5]
      (AspisAcceptance.natVec
        (dualFold (n := 64) alpha1
          (dualFold (n := 256) alpha0 (AspisR1.tensorPoint p)))) 0 =
      pointMle iota alpha0 alpha1 p r0 r1 r2 r3 r4 r5 := by
  have hpoint : AspisR1.tensorPoint p =
      fun i : Fin 1024 => tensor [pointFactor p 0, pointFactor p 1,
        pointFactor p 2, pointFactor p 3, pointFactor p 4] i.val := by
    funext i
    exact tensorPoint_eq_tensor p i
  rw [hpoint]
  have h := five_factor_model iota alpha0 alpha1 (pointFactor p 0) (pointFactor p 1)
    [(r0, r1, pointFactor p 2), (r2, r3, pointFactor p 3),
      (r4, r5, pointFactor p 4)] (by simp)
  simpa only [challenges, factors, List.map_cons, List.map_nil, productDigits,
    pointMle, mul_one, mul_assoc] using h

#print axioms fold_point_eq_pointMle
end AspisWeightsFactors
