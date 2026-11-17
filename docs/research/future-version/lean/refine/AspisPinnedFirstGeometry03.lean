import AspisPinnedFirstGeometry02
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
theorem FirstGeometry03X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨39570,by omega⟩ = (word 1418726478 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(307643392:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 307643392 1418726478 120735976 CirclePower307643392)]
  rfl
#print axioms FirstGeometry03X
theorem FirstGeometry03Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨39570,by omega⟩ = (word 120735976 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(307643392:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 307643392 1418726478 120735976 CirclePower307643392)]
  rfl
#print axioms FirstGeometry03Y
end AspisRefine.PinnedArithmetic
