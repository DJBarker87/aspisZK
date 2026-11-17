import AspisPinnedProductChunk32
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry18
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
theorem ProductQuery18Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨18,by omega⟩) ⟨4,by omega⟩ = (1101401237:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry18X2
theorem ProductQuery18Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨18,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2439 := by
  rw [ProductQuery18Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (1101401237:M31Exact) = (word 1101401237 0 0 0 0 0 0 0) from embedded_scalar_word 1101401237]
  simp only [ProductNode2381,ProductNode2382,ProductNode2383,ProductNode2384,ProductNode2385,ProductNode2386,ProductNode2387,ProductNode2388,ProductNode2389,ProductNode2390,ProductNode2391,ProductNode2392,ProductNode2393,ProductNode2394,ProductNode2395,ProductNode2396,ProductNode2397,ProductNode2398,ProductNode2399,ProductNode2400,ProductNode2401,ProductNode2402,ProductNode2403,ProductNode2404,ProductNode2405,ProductNode2406,ProductNode2407,ProductNode2408,ProductNode2409,ProductNode2410,ProductNode2411,ProductNode2412,ProductNode2413,ProductNode2414,ProductNode2415,ProductNode2416,ProductNode2417,ProductNode2418,ProductNode2419,ProductNode2420,ProductNode2421,ProductNode2422,ProductNode2423,ProductNode2424,ProductNode2425,ProductNode2426,ProductNode2427,ProductNode2428,ProductNode2434,ProductNode2435,ProductNode2436,ProductNode2437,ProductNode2438,ProductNode2439,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery18Geometry
#print axioms ProductQuery18Shape
end AspisRefine.PinnedArithmetic
