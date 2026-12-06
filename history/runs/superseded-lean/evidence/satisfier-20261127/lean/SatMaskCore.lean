import MaskEncoding42b

noncomputable section
namespace PTOP.Satisfier
open Polynomial AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] I3.selectedMaskPolynomial I3.maskHornerPolynomial I3.maskCoefficientPolynomial

/-- The selected mask reads exactly the 16 trace lanes, 10 mask lanes, and lane 27. -/
theorem mask_map_congr (coord : Nat → Polynomial QM31Exact)
    (v w : Fin 29 → Polynomial QM31Exact)
    (hc : ∀ i, i < 16 → v (I3.maskIndex41 i) = w (I3.maskIndex41 i))
    (hm : ∀ i, i < 10 → v (I3.maskIndex41 (16+i)) = w (I3.maskIndex41 (16+i)))
    (hg : v 27 = w 27) : I3.selectedMaskMap41 coord v = I3.selectedMaskMap41 coord w := by
  change I3.selectedMaskPolynomial (fun i => v (I3.maskIndex41 i))
    (fun i => v (I3.maskIndex41 (16+i))) (v 27) coord =
      I3.selectedMaskPolynomial (fun i => w (I3.maskIndex41 i))
        (fun i => w (I3.maskIndex41 (16+i))) (w 27) coord
  unfold I3.selectedMaskPolynomial
  rw [hg]
  congr 1
  unfold I3.maskHornerPolynomial
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold I3.maskCoefficientPolynomial I3.maskCoefficients
  apply I3.writerStage_congr
  · apply I3.writerStage_congr
    · rfl
    · intro i hi
      dsimp only
      rw [hc i hi]
  · intro i hi
    dsimp only
    rw [hm i hi]

#print axioms mask_map_congr
end PTOP.Satisfier
end
