import AspisPinnedProductChunk23
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry07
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
theorem ProductQuery07Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨7,by omega⟩) ⟨4,by omega⟩ = (1116619393:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry07X2
theorem ProductQuery07Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨7,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1790 := by
  rw [ProductQuery07Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1116619393:M31Exact) = (word 1116619393 0 0 0 0 0 0 0) from embedded_scalar_word 1116619393]
  simp only [ProductNode1732,ProductNode1733,ProductNode1734,ProductNode1735,ProductNode1736,ProductNode1737,ProductNode1738,ProductNode1739,ProductNode1740,ProductNode1741,ProductNode1742,ProductNode1743,ProductNode1744,ProductNode1745,ProductNode1746,ProductNode1747,ProductNode1748,ProductNode1749,ProductNode1750,ProductNode1751,ProductNode1752,ProductNode1753,ProductNode1754,ProductNode1755,ProductNode1756,ProductNode1757,ProductNode1758,ProductNode1759,ProductNode1760,ProductNode1761,ProductNode1762,ProductNode1763,ProductNode1764,ProductNode1765,ProductNode1766,ProductNode1767,ProductNode1768,ProductNode1769,ProductNode1770,ProductNode1771,ProductNode1772,ProductNode1773,ProductNode1774,ProductNode1775,ProductNode1776,ProductNode1777,ProductNode1778,ProductNode1779,ProductNode1785,ProductNode1786,ProductNode1787,ProductNode1788,ProductNode1789,ProductNode1790,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery07Geometry
#print axioms ProductQuery07Shape
end AspisRefine.PinnedArithmetic
