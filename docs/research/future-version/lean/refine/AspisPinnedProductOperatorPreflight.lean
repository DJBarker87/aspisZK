import AspisPinnedProductChunk10
import AspisPinnedProductShape
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
attribute [local irreducible] HAdd.hAdd HSub.hSub HMul.hMul HPow.hPow Inv.inv HDiv.hDiv Neg.neg
theorem ProductEq00OperatorPreflight : eqw (RingHom.id WideExact) ProductRoundList 0 = ProductNode0011 := by
  simp only [ProductNode0000,ProductNode0001,ProductNode0002,ProductNode0003,ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0008,ProductNode0009,ProductNode0010,ProductNode0011,eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]
  simp only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,ite_true,ite_false]
  rfl
#print axioms ProductEq00OperatorPreflight
end AspisRefine.PinnedArithmetic
