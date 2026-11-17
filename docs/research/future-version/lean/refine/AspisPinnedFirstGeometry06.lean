import AspisPinnedFirstGeometry05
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
theorem FirstGeometry06X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨190760,by omega⟩ = (word 675735063 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(86365184:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 86365184 675735063 605453094 CirclePower86365184)]
  rfl
#print axioms FirstGeometry06X
theorem FirstGeometry06Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨190760,by omega⟩ = (word 605453094 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(86365184:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 86365184 675735063 605453094 CirclePower86365184)]
  rfl
#print axioms FirstGeometry06Y
end AspisRefine.PinnedArithmetic
