import AspisPinnedProductFiniteValues
import AspisPinnedProductPart0
import AspisPinnedProductPart1
import AspisPinnedProductPart2
import AspisPinnedProductPart3
import AspisPinnedProductPart4
import AspisPinnedProductPart5
import AspisPinnedProductPart6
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
def ProductParts : Fin 7 → WideExact := ![ProductNode0796,ProductNode0924,ProductNode1000,ProductNode1014,ProductNode1102,ProductNode1202,ProductNode1297]
theorem ProductPartsShape (z : Fin 2 → AspisR0.ChordGeometry.Point WideExact)
    (h0 : (z 0).val = (ProductNode1109,ProductNode1111))
    (h1 : (z 1).val = (ProductNode1209,ProductNode1211))
    : optimizedParts ProductSemantic z Opening0Point Opening1Point (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) = ProductParts := by
  funext j
  fin_cases j
  · change groupedInactiveTensor Opening0Point Opening1Point (fun j => eqw (RingHom.id WideExact) ProductRoundList j.val) = ProductNode0796
    exact ProductPart0Shape
  · change pointMle (RingHom.id WideExact) Opening0Point Opening1Point (SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0) (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) = ProductNode0924
    exact ProductPart1Shape
  · change pointMle (RingHom.id WideExact) Opening0Point Opening1Point (SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1) (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) = ProductNode1000
    exact ProductPart2Shape
  · change pointMle (RingHom.id WideExact) Opening0Point Opening1Point (SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2) (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) = ProductNode1014
    exact ProductPart3Shape
  · change factoredAt ProductRoundList (SelectedOpeningFunctionals.alpha ProductSemantic) Opening0Point Opening1Point = ProductNode1102
    exact ProductPart4Shape
  · change circleMle (RingHom.id WideExact) Opening0Point Opening1Point (z 0).val.1 (z 0).val.2 (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) = ProductNode1202
    rw [h0]
    exact ProductPart5Shape
  · change circleMle (RingHom.id WideExact) Opening0Point Opening1Point (z 1).val.1 (z 1).val.2 (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) = ProductNode1297
    rw [h1]
    exact ProductPart6Shape
theorem ProductRelationShape : (∑ j : Fin 7, PinnedKappa^j.val * ProductParts j) = ProductNode1318 := by
  simp only [ProductNode1298,ProductNode1299,ProductNode1300,ProductNode1301,ProductNode1302,ProductNode1303,ProductNode1304,ProductNode1305,ProductNode1306,ProductNode1307,ProductNode1308,ProductNode1309,ProductNode1310,ProductNode1311,ProductNode1312,ProductNode1313,ProductNode1314,ProductNode1315,ProductNode1316,ProductNode1317,ProductNode1318,ProductParts,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,Fin.val_ofNat,product_fin2_val00,product_fin2_val01,product_fin4_val00,product_fin4_val01,product_fin4_val02,product_fin4_val03,product_fin5_val00,product_fin5_val01,product_fin5_val02,product_fin5_val03,product_fin5_val04,product_fin7_val00,product_fin7_val01,product_fin7_val02,product_fin7_val03,product_fin7_val04,product_fin7_val05,product_fin7_val06,product_fin10_val00,product_fin10_val01,product_fin10_val02,product_fin10_val03,product_fin10_val04,product_fin10_val05,product_fin10_val06,product_fin10_val07,product_fin10_val08,product_fin10_val09,product_fin22_val00,product_fin22_val01,product_fin22_val02,product_fin22_val03,product_fin22_val04,product_fin22_val05,product_fin22_val06,product_fin22_val07,product_fin22_val08,product_fin22_val09,product_fin22_val10,product_fin22_val11,product_fin22_val12,product_fin22_val13,product_fin22_val14,product_fin22_val15,product_fin22_val16,product_fin22_val17,product_fin22_val18,product_fin22_val19,product_fin22_val20,product_fin22_val21,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
theorem ProductRelationValue (z : Fin 2 → AspisR0.ChordGeometry.Point WideExact)
    (h0 : (z 0).val = (ProductNode1109,ProductNode1111))
    (h1 : (z 1).val = (ProductNode1209,ProductNode1211))
    : optimizedRelWMle ProductSemantic z PinnedKappa Opening0Point Opening1Point (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) = (word 1718327208 935349898 943628357 985991915 1379453465 582783304 1739485201 971687293) := by
  unfold optimizedRelWMle
  rw [ProductPartsShape z h0 h1,ProductRelationShape]
  exact ProductNode1318Value
theorem ProductArithmetic : Final05Result = FinalMessageExtension *
    ((word 1718327208 935349898 943628357 985991915 1379453465 582783304 1739485201 971687293) + LiteralOpeningView.eK FinalLambda *
      (word 1818276575 764168892 1855185814 1061128019 0 0 0 0)) := by
  have h := ProductNode2685Value
  simp only [ProductNode2683,ProductNode2684,ProductNode2685,ProductNode1318Value,ProductNode2682Value] at h
  exact h.symm
#print axioms ProductPartsShape
#print axioms ProductRelationShape
#print axioms ProductRelationValue
#print axioms ProductArithmetic
end AspisRefine.PinnedArithmetic
