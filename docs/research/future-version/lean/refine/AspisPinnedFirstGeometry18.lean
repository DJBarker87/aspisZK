import AspisPinnedFirstGeometry17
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
theorem FirstGeometry18X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨121402,by omega⟩ = (word 266517972 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(387376128:Int)).val.1) = _
  rw [zpow_natCast]
  rw [congrArg Prod.fst CirclePower387376128]
  rfl
#print axioms FirstGeometry18X
theorem FirstGeometry18Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨121402,by omega⟩ = (word 1624669734 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(387376128:Int)).val.2) = _
  rw [zpow_natCast]
  rw [congrArg Prod.snd CirclePower387376128]
  rfl
#print axioms FirstGeometry18Y
end AspisRefine.PinnedArithmetic
