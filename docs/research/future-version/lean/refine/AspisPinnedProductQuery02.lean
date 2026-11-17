import AspisPinnedProductChunk19
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry02
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
attribute [local irreducible] AspisV5FriReleasedLineGeometry.storedLine17X AspisRefine.modelGeometry
theorem ProductQuery02Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨2,by omega⟩) ⟨4,by omega⟩ = (1816126438:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry02X2
theorem ProductQuery02Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨2,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1495 := by
  rw [ProductQuery02Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1816126438:M31Exact) = (word 1816126438 0 0 0 0 0 0 0) from embedded_scalar_word 1816126438]
  simp only [ProductNode1437,ProductNode1438,ProductNode1439,ProductNode1440,ProductNode1441,ProductNode1442,ProductNode1443,ProductNode1444,ProductNode1445,ProductNode1446,ProductNode1447,ProductNode1448,ProductNode1449,ProductNode1450,ProductNode1451,ProductNode1452,ProductNode1453,ProductNode1454,ProductNode1455,ProductNode1456,ProductNode1457,ProductNode1458,ProductNode1459,ProductNode1460,ProductNode1461,ProductNode1462,ProductNode1463,ProductNode1464,ProductNode1465,ProductNode1466,ProductNode1467,ProductNode1468,ProductNode1469,ProductNode1470,ProductNode1471,ProductNode1472,ProductNode1473,ProductNode1474,ProductNode1475,ProductNode1476,ProductNode1477,ProductNode1478,ProductNode1479,ProductNode1480,ProductNode1481,ProductNode1482,ProductNode1483,ProductNode1484,ProductNode1490,ProductNode1491,ProductNode1492,ProductNode1493,ProductNode1494,ProductNode1495,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery02Geometry
#print axioms ProductQuery02Shape
end AspisRefine.PinnedArithmetic
