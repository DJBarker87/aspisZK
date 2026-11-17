import AspisPinnedProductChunk26
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry10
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
theorem ProductQuery10Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨10,by omega⟩) ⟨4,by omega⟩ = (343411812:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry10X2
theorem ProductQuery10Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨10,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode1967 := by
  rw [ProductQuery10Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (343411812:M31Exact) = (word 343411812 0 0 0 0 0 0 0) from embedded_scalar_word 343411812]
  simp only [ProductNode1909,ProductNode1910,ProductNode1911,ProductNode1912,ProductNode1913,ProductNode1914,ProductNode1915,ProductNode1916,ProductNode1917,ProductNode1918,ProductNode1919,ProductNode1920,ProductNode1921,ProductNode1922,ProductNode1923,ProductNode1924,ProductNode1925,ProductNode1926,ProductNode1927,ProductNode1928,ProductNode1929,ProductNode1930,ProductNode1931,ProductNode1932,ProductNode1933,ProductNode1934,ProductNode1935,ProductNode1936,ProductNode1937,ProductNode1938,ProductNode1939,ProductNode1940,ProductNode1941,ProductNode1942,ProductNode1943,ProductNode1944,ProductNode1945,ProductNode1946,ProductNode1947,ProductNode1948,ProductNode1949,ProductNode1950,ProductNode1951,ProductNode1952,ProductNode1953,ProductNode1954,ProductNode1955,ProductNode1956,ProductNode1962,ProductNode1963,ProductNode1964,ProductNode1965,ProductNode1966,ProductNode1967,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery10Geometry
#print axioms ProductQuery10Shape
end AspisRefine.PinnedArithmetic
