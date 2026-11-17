import AspisPinnedProductChunk30
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry16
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
theorem ProductQuery16Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨16,by omega⟩) ⟨4,by omega⟩ = (770270429:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry16X2
theorem ProductQuery16Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨16,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2321 := by
  rw [ProductQuery16Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (770270429:M31Exact) = (word 770270429 0 0 0 0 0 0 0) from embedded_scalar_word 770270429]
  simp only [ProductNode2263,ProductNode2264,ProductNode2265,ProductNode2266,ProductNode2267,ProductNode2268,ProductNode2269,ProductNode2270,ProductNode2271,ProductNode2272,ProductNode2273,ProductNode2274,ProductNode2275,ProductNode2276,ProductNode2277,ProductNode2278,ProductNode2279,ProductNode2280,ProductNode2281,ProductNode2282,ProductNode2283,ProductNode2284,ProductNode2285,ProductNode2286,ProductNode2287,ProductNode2288,ProductNode2289,ProductNode2290,ProductNode2291,ProductNode2292,ProductNode2293,ProductNode2294,ProductNode2295,ProductNode2296,ProductNode2297,ProductNode2298,ProductNode2299,ProductNode2300,ProductNode2301,ProductNode2302,ProductNode2303,ProductNode2304,ProductNode2305,ProductNode2306,ProductNode2307,ProductNode2308,ProductNode2309,ProductNode2310,ProductNode2316,ProductNode2317,ProductNode2318,ProductNode2319,ProductNode2320,ProductNode2321,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery16Geometry
#print axioms ProductQuery16Shape
end AspisRefine.PinnedArithmetic
