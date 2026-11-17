import AspisPinnedProductChunk34
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry21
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
theorem ProductQuery21Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨21,by omega⟩) ⟨4,by omega⟩ = (968222885:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry21X2
theorem ProductQuery21Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨21,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2616 := by
  rw [ProductQuery21Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (968222885:M31Exact) = (word 968222885 0 0 0 0 0 0 0) from embedded_scalar_word 968222885]
  simp only [ProductNode2558,ProductNode2559,ProductNode2560,ProductNode2561,ProductNode2562,ProductNode2563,ProductNode2564,ProductNode2565,ProductNode2566,ProductNode2567,ProductNode2568,ProductNode2569,ProductNode2570,ProductNode2571,ProductNode2572,ProductNode2573,ProductNode2574,ProductNode2575,ProductNode2576,ProductNode2577,ProductNode2578,ProductNode2579,ProductNode2580,ProductNode2581,ProductNode2582,ProductNode2583,ProductNode2584,ProductNode2585,ProductNode2586,ProductNode2587,ProductNode2588,ProductNode2589,ProductNode2590,ProductNode2591,ProductNode2592,ProductNode2593,ProductNode2594,ProductNode2595,ProductNode2596,ProductNode2597,ProductNode2598,ProductNode2599,ProductNode2600,ProductNode2601,ProductNode2602,ProductNode2603,ProductNode2604,ProductNode2605,ProductNode2611,ProductNode2612,ProductNode2613,ProductNode2614,ProductNode2615,ProductNode2616,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery21Geometry
#print axioms ProductQuery21Shape
end AspisRefine.PinnedArithmetic
