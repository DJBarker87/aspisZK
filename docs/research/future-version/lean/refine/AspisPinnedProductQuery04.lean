import AspisPinnedProductChunk21
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry04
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
theorem ProductQuery04Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨4,by omega⟩) ⟨4,by omega⟩ = (1721215010:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry04X2
theorem ProductQuery04Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨4,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1613 := by
  rw [ProductQuery04Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1721215010:M31Exact) = (word 1721215010 0 0 0 0 0 0 0) from embedded_scalar_word 1721215010]
  simp only [ProductNode1555,ProductNode1556,ProductNode1557,ProductNode1558,ProductNode1559,ProductNode1560,ProductNode1561,ProductNode1562,ProductNode1563,ProductNode1564,ProductNode1565,ProductNode1566,ProductNode1567,ProductNode1568,ProductNode1569,ProductNode1570,ProductNode1571,ProductNode1572,ProductNode1573,ProductNode1574,ProductNode1575,ProductNode1576,ProductNode1577,ProductNode1578,ProductNode1579,ProductNode1580,ProductNode1581,ProductNode1582,ProductNode1583,ProductNode1584,ProductNode1585,ProductNode1586,ProductNode1587,ProductNode1588,ProductNode1589,ProductNode1590,ProductNode1591,ProductNode1592,ProductNode1593,ProductNode1594,ProductNode1595,ProductNode1596,ProductNode1597,ProductNode1598,ProductNode1599,ProductNode1600,ProductNode1601,ProductNode1602,ProductNode1608,ProductNode1609,ProductNode1610,ProductNode1611,ProductNode1612,ProductNode1613,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery04Geometry
#print axioms ProductQuery04Shape
end AspisRefine.PinnedArithmetic
