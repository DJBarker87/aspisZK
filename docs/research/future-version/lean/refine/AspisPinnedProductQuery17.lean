import AspisPinnedProductChunk31
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry17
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
theorem ProductQuery17Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨17,by omega⟩) ⟨4,by omega⟩ = (234342612:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry17X2
theorem ProductQuery17Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨17,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2380 := by
  rw [ProductQuery17Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (234342612:M31Exact) = (word 234342612 0 0 0 0 0 0 0) from embedded_scalar_word 234342612]
  simp only [ProductNode2322,ProductNode2323,ProductNode2324,ProductNode2325,ProductNode2326,ProductNode2327,ProductNode2328,ProductNode2329,ProductNode2330,ProductNode2331,ProductNode2332,ProductNode2333,ProductNode2334,ProductNode2335,ProductNode2336,ProductNode2337,ProductNode2338,ProductNode2339,ProductNode2340,ProductNode2341,ProductNode2342,ProductNode2343,ProductNode2344,ProductNode2345,ProductNode2346,ProductNode2347,ProductNode2348,ProductNode2349,ProductNode2350,ProductNode2351,ProductNode2352,ProductNode2353,ProductNode2354,ProductNode2355,ProductNode2356,ProductNode2357,ProductNode2358,ProductNode2359,ProductNode2360,ProductNode2361,ProductNode2362,ProductNode2363,ProductNode2364,ProductNode2365,ProductNode2366,ProductNode2367,ProductNode2368,ProductNode2369,ProductNode2375,ProductNode2376,ProductNode2377,ProductNode2378,ProductNode2379,ProductNode2380,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery17Geometry
#print axioms ProductQuery17Shape
end AspisRefine.PinnedArithmetic
