import AspisPinnedFirstGeometry03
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
theorem FirstGeometry04X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨208154,by omega⟩ = (word 1114215060 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(372061184:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 372061184 1114215060 1898022049 CirclePower372061184)]
  rfl
#print axioms FirstGeometry04X
theorem FirstGeometry04Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨208154,by omega⟩ = (word 1898022049 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(372061184:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 372061184 1114215060 1898022049 CirclePower372061184)]
  rfl
#print axioms FirstGeometry04Y
end AspisRefine.PinnedArithmetic
