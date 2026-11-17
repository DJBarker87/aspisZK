import AspisPinnedProductChunk29
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry14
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
theorem ProductQuery14Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨14,by omega⟩) ⟨4,by omega⟩ = (1880838894:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry14X2
theorem ProductQuery14Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨14,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2203 := by
  rw [ProductQuery14Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1880838894:M31Exact) = (word 1880838894 0 0 0 0 0 0 0) from embedded_scalar_word 1880838894]
  simp only [ProductNode2145,ProductNode2146,ProductNode2147,ProductNode2148,ProductNode2149,ProductNode2150,ProductNode2151,ProductNode2152,ProductNode2153,ProductNode2154,ProductNode2155,ProductNode2156,ProductNode2157,ProductNode2158,ProductNode2159,ProductNode2160,ProductNode2161,ProductNode2162,ProductNode2163,ProductNode2164,ProductNode2165,ProductNode2166,ProductNode2167,ProductNode2168,ProductNode2169,ProductNode2170,ProductNode2171,ProductNode2172,ProductNode2173,ProductNode2174,ProductNode2175,ProductNode2176,ProductNode2177,ProductNode2178,ProductNode2179,ProductNode2180,ProductNode2181,ProductNode2182,ProductNode2183,ProductNode2184,ProductNode2185,ProductNode2186,ProductNode2187,ProductNode2188,ProductNode2189,ProductNode2190,ProductNode2191,ProductNode2192,ProductNode2198,ProductNode2199,ProductNode2200,ProductNode2201,ProductNode2202,ProductNode2203,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery14Geometry
#print axioms ProductQuery14Shape
end AspisRefine.PinnedArithmetic
