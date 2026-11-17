import AspisPinnedProductFiniteValues
import AspisPinnedProductQuery00
import AspisPinnedProductQuery01
import AspisPinnedProductQuery02
import AspisPinnedProductQuery03
import AspisPinnedProductQuery04
import AspisPinnedProductQuery05
import AspisPinnedProductQuery06
import AspisPinnedProductQuery07
import AspisPinnedProductQuery08
import AspisPinnedProductQuery09
import AspisPinnedProductQuery10
import AspisPinnedProductQuery11
import AspisPinnedProductQuery12
import AspisPinnedProductQuery13
import AspisPinnedProductQuery14
import AspisPinnedProductQuery15
import AspisPinnedProductQuery16
import AspisPinnedProductQuery17
import AspisPinnedProductQuery18
import AspisPinnedProductQuery19
import AspisPinnedProductQuery20
import AspisPinnedProductQuery21
import AspisPinnedProductChunk35
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] HAdd.hAdd HSub.hSub HMul.hMul HPow.hPow HDiv.hDiv Neg.neg
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
theorem ProductQueryVector :
    (fun j : Fin 22 => (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList
      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact
        (2*(AspisRefine.modelGeometry (pinnedQueries j) ⟨4,by omega⟩)^2-1)))).prod) =
      ![ProductNode1377,ProductNode1436,ProductNode1495,ProductNode1554,ProductNode1613,ProductNode1672,ProductNode1731,ProductNode1790,ProductNode1849,ProductNode1908,ProductNode1967,ProductNode2026,ProductNode2085,ProductNode2144,ProductNode2203,ProductNode2262,ProductNode2321,ProductNode2380,ProductNode2439,ProductNode2498,ProductNode2557,ProductNode2616] := by
  funext j
  fin_cases j
  · exact ProductQuery00Shape
  · exact ProductQuery01Shape
  · exact ProductQuery02Shape
  · exact ProductQuery03Shape
  · exact ProductQuery04Shape
  · exact ProductQuery05Shape
  · exact ProductQuery06Shape
  · exact ProductQuery07Shape
  · exact ProductQuery08Shape
  · exact ProductQuery09Shape
  · exact ProductQuery10Shape
  · exact ProductQuery11Shape
  · exact ProductQuery12Shape
  · exact ProductQuery13Shape
  · exact ProductQuery14Shape
  · exact ProductQuery15Shape
  · exact ProductQuery16Shape
  · exact ProductQuery17Shape
  · exact ProductQuery18Shape
  · exact ProductQuery19Shape
  · exact ProductQuery20Shape
  · exact ProductQuery21Shape
theorem ProductQuerySumShape : (∑ j : Fin 22, (LiteralOpeningView.eK PinnedRho)^j.val *
    (![ProductNode1377,ProductNode1436,ProductNode1495,ProductNode1554,ProductNode1613,ProductNode1672,ProductNode1731,ProductNode1790,ProductNode1849,ProductNode1908,ProductNode1967,ProductNode2026,ProductNode2085,ProductNode2144,ProductNode2203,ProductNode2262,ProductNode2321,ProductNode2380,ProductNode2439,ProductNode2498,ProductNode2557,ProductNode2616] : Fin 22 → WideExact) j) = ProductNode2682 := by
  simp only [ProductNode2617,ProductNode2618,ProductNode2619,ProductNode2620,ProductNode2621,ProductNode2622,ProductNode2623,ProductNode2624,ProductNode2625,ProductNode2626,ProductNode2627,ProductNode2628,ProductNode2629,ProductNode2630,ProductNode2631,ProductNode2632,ProductNode2633,ProductNode2634,ProductNode2635,ProductNode2636,ProductNode2637,ProductNode2638,ProductNode2639,ProductNode2640,ProductNode2641,ProductNode2642,ProductNode2643,ProductNode2644,ProductNode2645,ProductNode2646,ProductNode2647,ProductNode2648,ProductNode2649,ProductNode2650,ProductNode2651,ProductNode2652,ProductNode2653,ProductNode2654,ProductNode2655,ProductNode2656,ProductNode2657,ProductNode2658,ProductNode2659,ProductNode2660,ProductNode2661,ProductNode2662,ProductNode2663,ProductNode2664,ProductNode2665,ProductNode2666,ProductNode2667,ProductNode2668,ProductNode2669,ProductNode2670,ProductNode2671,ProductNode2672,ProductNode2673,ProductNode2674,ProductNode2675,ProductNode2676,ProductNode2677,ProductNode2678,ProductNode2679,ProductNode2680,ProductNode2681,ProductNode2682,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,Fin.val_ofNat,product_fin2_val00,product_fin2_val01,product_fin4_val00,product_fin4_val01,product_fin4_val02,product_fin4_val03,product_fin5_val00,product_fin5_val01,product_fin5_val02,product_fin5_val03,product_fin5_val04,product_fin7_val00,product_fin7_val01,product_fin7_val02,product_fin7_val03,product_fin7_val04,product_fin7_val05,product_fin7_val06,product_fin10_val00,product_fin10_val01,product_fin10_val02,product_fin10_val03,product_fin10_val04,product_fin10_val05,product_fin10_val06,product_fin10_val07,product_fin10_val08,product_fin10_val09,product_fin22_val00,product_fin22_val01,product_fin22_val02,product_fin22_val03,product_fin22_val04,product_fin22_val05,product_fin22_val06,product_fin22_val07,product_fin22_val08,product_fin22_val09,product_fin22_val10,product_fin22_val11,product_fin22_val12,product_fin22_val13,product_fin22_val14,product_fin22_val15,product_fin22_val16,product_fin22_val17,product_fin22_val18,product_fin22_val19,product_fin22_val20,product_fin22_val21,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
theorem ProductQuerySumValue : (∑ j : Fin 22, (LiteralOpeningView.eK PinnedRho)^j.val * (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact (2*(AspisRefine.modelGeometry (pinnedQueries j) ⟨4,by omega⟩)^2-1)))).prod) =
      (word 1818276575 764168892 1855185814 1061128019 0 0 0 0) := by
  have ht (j : Fin 22) : (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact (2*(AspisRefine.modelGeometry (pinnedQueries j) ⟨4,by omega⟩)^2-1)))).prod = (![ProductNode1377,ProductNode1436,ProductNode1495,ProductNode1554,ProductNode1613,ProductNode1672,ProductNode1731,ProductNode1790,ProductNode1849,ProductNode1908,ProductNode1967,ProductNode2026,ProductNode2085,ProductNode2144,ProductNode2203,ProductNode2262,ProductNode2321,ProductNode2380,ProductNode2439,ProductNode2498,ProductNode2557,ProductNode2616] : Fin 22 → WideExact) j := congrFun ProductQueryVector j
  simp_rw [ht]
  rw [ProductQuerySumShape]
  exact ProductNode2682Value
#print axioms ProductQueryVector
#print axioms ProductQuerySumShape
#print axioms ProductQuerySumValue
end AspisRefine.PinnedArithmetic
