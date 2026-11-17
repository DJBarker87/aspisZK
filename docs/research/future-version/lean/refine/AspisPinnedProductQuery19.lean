import AspisPinnedProductChunk33
import AspisPinnedProductShape
import AspisPinnedFinalCoordinates
import AspisPinnedSecondGeometry19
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
theorem ProductQuery19Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨19,by omega⟩) ⟨4,by omega⟩ = (408230653:M31Exact) := by
  rw [product_geometry]
  exact SecondGeometry19X2
theorem ProductQuery19Shape :
    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨19,by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = ProductNode2498 := by
  rw [ProductQuery19Geometry,product_map_node]
  rw [show algebraMap M31Exact WideExact (408230653:M31Exact) = (word 408230653 0 0 0 0 0 0 0) from embedded_scalar_word 408230653]
  simp only [ProductNode2440,ProductNode2441,ProductNode2442,ProductNode2443,ProductNode2444,ProductNode2445,ProductNode2446,ProductNode2447,ProductNode2448,ProductNode2449,ProductNode2450,ProductNode2451,ProductNode2452,ProductNode2453,ProductNode2454,ProductNode2455,ProductNode2456,ProductNode2457,ProductNode2458,ProductNode2459,ProductNode2460,ProductNode2461,ProductNode2462,ProductNode2463,ProductNode2464,ProductNode2465,ProductNode2466,ProductNode2467,ProductNode2468,ProductNode2469,ProductNode2470,ProductNode2471,ProductNode2472,ProductNode2473,ProductNode2474,ProductNode2475,ProductNode2476,ProductNode2477,ProductNode2478,ProductNode2479,ProductNode2480,ProductNode2481,ProductNode2482,ProductNode2483,ProductNode2484,ProductNode2485,ProductNode2486,ProductNode2487,ProductNode2493,ProductNode2494,ProductNode2495,ProductNode2496,ProductNode2497,ProductNode2498,ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductQuery19Geometry
#print axioms ProductQuery19Shape
end AspisRefine.PinnedArithmetic
