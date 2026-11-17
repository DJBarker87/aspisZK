import AspisPinnedProductChunk23
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry06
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
theorem ProductQuery06Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨6,by omega⟩) ⟨4,by omega⟩ = (277653751:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry06X2
theorem ProductQuery06Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨6,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1731 := by
  rw [ProductQuery06Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (277653751:M31Exact) = (word 277653751 0 0 0 0 0 0 0) from embedded_scalar_word 277653751]
  simp only [ProductNode1673,ProductNode1674,ProductNode1675,ProductNode1676,ProductNode1677,ProductNode1678,ProductNode1679,ProductNode1680,ProductNode1681,ProductNode1682,ProductNode1683,ProductNode1684,ProductNode1685,ProductNode1686,ProductNode1687,ProductNode1688,ProductNode1689,ProductNode1690,ProductNode1691,ProductNode1692,ProductNode1693,ProductNode1694,ProductNode1695,ProductNode1696,ProductNode1697,ProductNode1698,ProductNode1699,ProductNode1700,ProductNode1701,ProductNode1702,ProductNode1703,ProductNode1704,ProductNode1705,ProductNode1706,ProductNode1707,ProductNode1708,ProductNode1709,ProductNode1710,ProductNode1711,ProductNode1712,ProductNode1713,ProductNode1714,ProductNode1715,ProductNode1716,ProductNode1717,ProductNode1718,ProductNode1719,ProductNode1720,ProductNode1726,ProductNode1727,ProductNode1728,ProductNode1729,ProductNode1730,ProductNode1731,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery06Geometry
#print axioms ProductQuery06Shape
end AspisRefine.PinnedArithmetic
