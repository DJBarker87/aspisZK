import AspisPinnedProductChunk34
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry20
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
theorem ProductQuery20Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨20,by omega⟩) ⟨4,by omega⟩ = (875224046:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry20X2
theorem ProductQuery20Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨20,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2557 := by
  rw [ProductQuery20Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (875224046:M31Exact) = (word 875224046 0 0 0 0 0 0 0) from embedded_scalar_word 875224046]
  simp only [ProductNode2499,ProductNode2500,ProductNode2501,ProductNode2502,ProductNode2503,ProductNode2504,ProductNode2505,ProductNode2506,ProductNode2507,ProductNode2508,ProductNode2509,ProductNode2510,ProductNode2511,ProductNode2512,ProductNode2513,ProductNode2514,ProductNode2515,ProductNode2516,ProductNode2517,ProductNode2518,ProductNode2519,ProductNode2520,ProductNode2521,ProductNode2522,ProductNode2523,ProductNode2524,ProductNode2525,ProductNode2526,ProductNode2527,ProductNode2528,ProductNode2529,ProductNode2530,ProductNode2531,ProductNode2532,ProductNode2533,ProductNode2534,ProductNode2535,ProductNode2536,ProductNode2537,ProductNode2538,ProductNode2539,ProductNode2540,ProductNode2541,ProductNode2542,ProductNode2543,ProductNode2544,ProductNode2545,ProductNode2546,ProductNode2552,ProductNode2553,ProductNode2554,ProductNode2555,ProductNode2556,ProductNode2557,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery20Geometry
#print axioms ProductQuery20Shape
end AspisRefine.PinnedArithmetic
