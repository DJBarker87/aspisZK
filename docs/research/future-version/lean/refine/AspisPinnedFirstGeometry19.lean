import AspisPinnedFirstGeometry18
import AspisPinnedFirstGeometryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
open AspisCircleGroupOrder
theorem FirstGeometry19X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨165038,by omega⟩ = (word 768647957 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(491279360:Int)).val.1) = _
  exact first_circle_X 491279360 768647957 2104386432 CirclePower491279360
#print axioms FirstGeometry19X
theorem FirstGeometry19Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨165038,by omega⟩ = (word 2104386432 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(491279360:Int)).val.2) = _
  exact first_circle_Y 491279360 768647957 2104386432 CirclePower491279360
#print axioms FirstGeometry19Y
end AspisRefine.PinnedArithmetic
