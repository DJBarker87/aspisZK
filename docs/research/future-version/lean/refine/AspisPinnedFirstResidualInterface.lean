import AspisPinnedFirstFoldCertificates
import AspisPairResidualBridge
/-! Project the first residual before substituting the large recorded data. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower
attribute [local irreducible] FirstFold.foldWord TwoFoldExtraction.batchedWord

theorem first_residual_selected (payloads : SelectedOpeningData.Payloads)
    (W : Fin 29 → MatchingSupport.InitialWord WideExact)
    (V : MatchingSupport.FinalWord WideExact)
    (F : Fin 6 → MatchingSupport.Functional WideExact)
    (F0 : MatchingSupport.Functional WideExact)
    (gamma kappa alpha0 alpha1 : WideExact) (q : Fin 22 → Fin 262144) (j : Fin 22) :
    AspisPairResidual.firstResiduals
      (SelectedOpeningData.data payloads W V F F0 gamma kappa alpha0 alpha1) q j =
      FirstFold.foldWord alpha0 (TwoFoldExtraction.batchedWord W gamma) (q j) - V (q j) := by
  unfold AspisPairResidual.firstResiduals
  simp only [SelectedOpeningData.data]

#print axioms first_residual_selected
end AspisRefine.PinnedArithmetic
