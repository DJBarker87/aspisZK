import AspisPinnedFirstGeometry04
import AspisPinnedFirstFoldCertificates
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
theorem FirstGeometry05X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨79656,by omega⟩ = (word 1909467497 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(87761920:Int)).val.1) = _
  rw [zpow_natCast]
  rw [congrArg Prod.fst CirclePower87761920]
  rfl
#print axioms FirstGeometry05X
theorem FirstGeometry05Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨79656,by omega⟩ = (word 1781398348 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(87761920:Int)).val.2) = _
  rw [zpow_natCast]
  rw [congrArg Prod.snd CirclePower87761920]
  rfl
#print axioms FirstGeometry05Y
end AspisRefine.PinnedArithmetic
