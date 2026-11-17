import AspisPinnedProductChunk24
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry08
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
theorem ProductQuery08Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨8,by omega⟩) ⟨4,by omega⟩ = (1296707027:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry08X2
theorem ProductQuery08Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨8,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1849 := by
  rw [ProductQuery08Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1296707027:M31Exact) = (word 1296707027 0 0 0 0 0 0 0) from embedded_scalar_word 1296707027]
  simp only [ProductNode1791,ProductNode1792,ProductNode1793,ProductNode1794,ProductNode1795,ProductNode1796,ProductNode1797,ProductNode1798,ProductNode1799,ProductNode1800,ProductNode1801,ProductNode1802,ProductNode1803,ProductNode1804,ProductNode1805,ProductNode1806,ProductNode1807,ProductNode1808,ProductNode1809,ProductNode1810,ProductNode1811,ProductNode1812,ProductNode1813,ProductNode1814,ProductNode1815,ProductNode1816,ProductNode1817,ProductNode1818,ProductNode1819,ProductNode1820,ProductNode1821,ProductNode1822,ProductNode1823,ProductNode1824,ProductNode1825,ProductNode1826,ProductNode1827,ProductNode1828,ProductNode1829,ProductNode1830,ProductNode1831,ProductNode1832,ProductNode1833,ProductNode1834,ProductNode1835,ProductNode1836,ProductNode1837,ProductNode1838,ProductNode1844,ProductNode1845,ProductNode1846,ProductNode1847,ProductNode1848,ProductNode1849,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery08Geometry
#print axioms ProductQuery08Shape
end AspisRefine.PinnedArithmetic
