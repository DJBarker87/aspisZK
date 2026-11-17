import AspisPinnedFirstGeometry00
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
theorem FirstGeometry01X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨143612,by omega⟩ = (word 1574952583 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(264442880:Int)).val.1) = _
  rw [zpow_natCast]
  rw [congrArg Prod.fst CirclePower264442880]
  rfl
#print axioms FirstGeometry01X
theorem FirstGeometry01Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨143612,by omega⟩ = (word 90144755 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(264442880:Int)).val.2) = _
  rw [zpow_natCast]
  rw [congrArg Prod.snd CirclePower264442880]
  rfl
#print axioms FirstGeometry01Y
end AspisRefine.PinnedArithmetic
