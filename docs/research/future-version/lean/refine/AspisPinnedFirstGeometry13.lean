import AspisPinnedFirstGeometry12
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
theorem FirstGeometry13X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨216710,by omega⟩ = (word 876200294 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(408728576:Int)).val.1) = _
  exact first_circle_X 408728576 876200294 555983001 CirclePower408728576
#print axioms FirstGeometry13X
theorem FirstGeometry13Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨216710,by omega⟩ = (word 555983001 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(408728576:Int)).val.2) = _
  exact first_circle_Y 408728576 876200294 555983001 CirclePower408728576
#print axioms FirstGeometry13Y
end AspisRefine.PinnedArithmetic
