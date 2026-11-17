import AspisPinnedFirstGeometry07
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
theorem FirstGeometry08X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨236470,by omega⟩ = (word 754347900 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(460747776:Int)).val.1) = _
  exact first_circle_X 460747776 754347900 1221887053 CirclePower460747776
#print axioms FirstGeometry08X
theorem FirstGeometry08Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨236470,by omega⟩ = (word 1221887053 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(460747776:Int)).val.2) = _
  exact first_circle_Y 460747776 754347900 1221887053 CirclePower460747776
#print axioms FirstGeometry08Y
end AspisRefine.PinnedArithmetic
