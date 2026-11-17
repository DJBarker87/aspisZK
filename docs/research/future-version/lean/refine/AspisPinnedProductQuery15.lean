import AspisPinnedProductChunk30
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry15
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
theorem ProductQuery15Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨15,by omega⟩) ⟨4,by omega⟩ = (367815756:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry15X2
theorem ProductQuery15Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨15,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2262 := by
  rw [ProductQuery15Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (367815756:M31Exact) = (word 367815756 0 0 0 0 0 0 0) from embedded_scalar_word 367815756]
  simp only [ProductNode2204,ProductNode2205,ProductNode2206,ProductNode2207,ProductNode2208,ProductNode2209,ProductNode2210,ProductNode2211,ProductNode2212,ProductNode2213,ProductNode2214,ProductNode2215,ProductNode2216,ProductNode2217,ProductNode2218,ProductNode2219,ProductNode2220,ProductNode2221,ProductNode2222,ProductNode2223,ProductNode2224,ProductNode2225,ProductNode2226,ProductNode2227,ProductNode2228,ProductNode2229,ProductNode2230,ProductNode2231,ProductNode2232,ProductNode2233,ProductNode2234,ProductNode2235,ProductNode2236,ProductNode2237,ProductNode2238,ProductNode2239,ProductNode2240,ProductNode2241,ProductNode2242,ProductNode2243,ProductNode2244,ProductNode2245,ProductNode2246,ProductNode2247,ProductNode2248,ProductNode2249,ProductNode2250,ProductNode2251,ProductNode2257,ProductNode2258,ProductNode2259,ProductNode2260,ProductNode2261,ProductNode2262,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery15Geometry
#print axioms ProductQuery15Shape
end AspisRefine.PinnedArithmetic
