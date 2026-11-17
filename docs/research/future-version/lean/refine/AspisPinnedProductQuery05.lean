import AspisPinnedProductChunk22
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry05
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
theorem ProductQuery05Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨5,by omega⟩) ⟨4,by omega⟩ = (1084303324:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry05X2
theorem ProductQuery05Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨5,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1672 := by
  rw [ProductQuery05Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1084303324:M31Exact) = (word 1084303324 0 0 0 0 0 0 0) from embedded_scalar_word 1084303324]
  simp only [ProductNode1614,ProductNode1615,ProductNode1616,ProductNode1617,ProductNode1618,ProductNode1619,ProductNode1620,ProductNode1621,ProductNode1622,ProductNode1623,ProductNode1624,ProductNode1625,ProductNode1626,ProductNode1627,ProductNode1628,ProductNode1629,ProductNode1630,ProductNode1631,ProductNode1632,ProductNode1633,ProductNode1634,ProductNode1635,ProductNode1636,ProductNode1637,ProductNode1638,ProductNode1639,ProductNode1640,ProductNode1641,ProductNode1642,ProductNode1643,ProductNode1644,ProductNode1645,ProductNode1646,ProductNode1647,ProductNode1648,ProductNode1649,ProductNode1650,ProductNode1651,ProductNode1652,ProductNode1653,ProductNode1654,ProductNode1655,ProductNode1656,ProductNode1657,ProductNode1658,ProductNode1659,ProductNode1660,ProductNode1661,ProductNode1667,ProductNode1668,ProductNode1669,ProductNode1670,ProductNode1671,ProductNode1672,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery05Geometry
#print axioms ProductQuery05Shape
end AspisRefine.PinnedArithmetic
