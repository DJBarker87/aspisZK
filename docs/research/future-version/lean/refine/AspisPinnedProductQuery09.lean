import AspisPinnedProductChunk25
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry09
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
theorem ProductQuery09Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨9,by omega⟩) ⟨4,by omega⟩ = (2105298037:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry09X2
theorem ProductQuery09Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨9,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1908 := by
  rw [ProductQuery09Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (2105298037:M31Exact) = (word 2105298037 0 0 0 0 0 0 0) from embedded_scalar_word 2105298037]
  simp only [ProductNode1850,ProductNode1851,ProductNode1852,ProductNode1853,ProductNode1854,ProductNode1855,ProductNode1856,ProductNode1857,ProductNode1858,ProductNode1859,ProductNode1860,ProductNode1861,ProductNode1862,ProductNode1863,ProductNode1864,ProductNode1865,ProductNode1866,ProductNode1867,ProductNode1868,ProductNode1869,ProductNode1870,ProductNode1871,ProductNode1872,ProductNode1873,ProductNode1874,ProductNode1875,ProductNode1876,ProductNode1877,ProductNode1878,ProductNode1879,ProductNode1880,ProductNode1881,ProductNode1882,ProductNode1883,ProductNode1884,ProductNode1885,ProductNode1886,ProductNode1887,ProductNode1888,ProductNode1889,ProductNode1890,ProductNode1891,ProductNode1892,ProductNode1893,ProductNode1894,ProductNode1895,ProductNode1896,ProductNode1897,ProductNode1903,ProductNode1904,ProductNode1905,ProductNode1906,ProductNode1907,ProductNode1908,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery09Geometry
#print axioms ProductQuery09Shape
end AspisRefine.PinnedArithmetic
