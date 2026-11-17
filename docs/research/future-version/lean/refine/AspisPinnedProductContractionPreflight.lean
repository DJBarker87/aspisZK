import AspisPinnedProductChunk12
import AspisPinnedProductPoints
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] AspisR1.RoundPairing.quarter Inv.inv
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
def ProductOperatorFactor : Fin 4 → AspisWideTower.WideExact := ![ProductNode0839,ProductNode0840,ProductNode0841,ProductNode0842]
attribute [local irreducible] ProductNode0839 ProductNode0840 ProductNode0841 ProductNode0842
attribute [local irreducible] HAdd.hAdd HSub.hSub HMul.hMul HPow.hPow HDiv.hDiv Neg.neg
theorem ProductOperatorContractionPreflight : scalarFactor Opening0Point (ProductOperatorFactor) = ProductNode0875 := by
  rw [product_scalar_shape]
  simp only [ProductNode0757,ProductNode0759,ProductNode0760,ProductNode0761,ProductNode0867,ProductNode0868,ProductNode0869,ProductNode0870,ProductNode0871,ProductNode0872,ProductNode0873,ProductNode0874,ProductNode0875,ProductOperatorFactor,product_word_zero,product_word_one,pow_zero,pow_one,zero_add,add_zero,one_mul,mul_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ]
  trace_state
  rfl
#print axioms ProductOperatorContractionPreflight
end AspisRefine.PinnedArithmetic
