import AspisPinnedProductGroup00
import AspisPinnedProductGroup01
import AspisPinnedProductGroup02
import AspisPinnedProductGroup03
import AspisPinnedProductGroup04
import AspisPinnedProductGroup05
import AspisPinnedProductGroup06
import AspisPinnedProductGroup07
import AspisPinnedProductGroup08
import AspisPinnedProductGroup09
import AspisPinnedProductGroup10
import AspisPinnedProductGroup11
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
attribute [local irreducible] ProductNode0011 ProductNode0012 ProductNode0014 ProductNode0015 ProductNode0018 ProductNode0019 ProductNode0021 ProductNode0022 ProductNode0026 ProductNode0027 ProductNode0029 ProductNode0030 ProductNode0033 ProductNode0034 ProductNode0036 ProductNode0037 ProductNode0042 ProductNode0043 ProductNode0045 ProductNode0046 ProductNode0049 ProductNode0050 ProductNode0052 ProductNode0053 ProductNode0057 ProductNode0058 ProductNode0060 ProductNode0061 ProductNode0064 ProductNode0065 ProductNode0067 ProductNode0068 ProductNode0074 ProductNode0075 ProductNode0077 ProductNode0078 ProductNode0081 ProductNode0082 ProductNode0084 ProductNode0085 ProductNode0089 ProductNode0090 ProductNode0092 ProductNode0093 ProductNode0096 ProductNode0097 ProductNode0099 ProductNode0100 ProductNode0105 ProductNode0106 ProductNode0108 ProductNode0109 ProductNode0112 ProductNode0113 ProductNode0115 ProductNode0116 ProductNode0120 ProductNode0121 ProductNode0123 ProductNode0124 ProductNode0127 ProductNode0128 ProductNode0130 ProductNode0131
def ProductGroups : Fin 12 → WideExact := ![ProductNode0195,ProductNode0197,ProductNode0248,ProductNode0252,ProductNode0309,ProductNode0368,ProductNode0428,ProductNode0492,ProductNode0540,ProductNode0586,ProductNode0638,ProductNode0687]
theorem ProductGroupsShape : groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val) = ProductGroups := by
  rw [ProductEqsShape]
  funext g
  fin_cases g
  · change product_segment ProductGroup00Vector 0 64 (by omega) = ProductNode0195
    exact ProductGroup00Tail00
  · change product_segment ProductGroup01Vector 0 64 (by omega) = ProductNode0197
    exact ProductGroup01Tail00
  · change product_segment ProductGroup02Vector 0 64 (by omega) = ProductNode0248
    exact ProductGroup02Tail00
  · change product_segment ProductGroup03Vector 0 64 (by omega) = ProductNode0252
    exact ProductGroup03Tail00
  · change product_segment ProductGroup04Vector 0 64 (by omega) = ProductNode0309
    exact ProductGroup04Tail00
  · change product_segment ProductGroup05Vector 0 64 (by omega) = ProductNode0368
    exact ProductGroup05Tail00
  · change product_segment ProductGroup06Vector 0 64 (by omega) = ProductNode0428
    exact ProductGroup06Tail00
  · change product_segment ProductGroup07Vector 0 64 (by omega) = ProductNode0492
    exact ProductGroup07Tail00
  · change product_segment ProductGroup08Vector 0 64 (by omega) = ProductNode0540
    exact ProductGroup08Tail00
  · change product_segment ProductGroup09Vector 0 64 (by omega) = ProductNode0586
    exact ProductGroup09Tail00
  · change product_segment ProductGroup10Vector 0 64 (by omega) = ProductNode0638
    exact ProductGroup10Tail00
  · change product_segment ProductGroup11Vector 0 64 (by omega) = ProductNode0687
    exact ProductGroup11Tail00
def ProductColumns : Fin 16 → WideExact := ![ProductNode0695,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0708,ProductNode0711,ProductNode0723,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0697,ProductNode0733,ProductNode0743,ProductNode0754]
attribute [local irreducible] ProductNode0195 ProductNode0197 ProductNode0248 ProductNode0252 ProductNode0309 ProductNode0368 ProductNode0428 ProductNode0492 ProductNode0540 ProductNode0586 ProductNode0638 ProductNode0687
theorem ProductColumnsShape : (fun s => maskColumn (groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val)) s) = ProductColumns := by
  rw [ProductGroupsShape]
  funext t
  fin_cases t
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0694,ProductNode0695,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0698,ProductNode0699,ProductNode0700,ProductNode0701,ProductNode0702,ProductNode0703,ProductNode0704,ProductNode0705,ProductNode0706,ProductNode0707,ProductNode0708,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0709,ProductNode0710,ProductNode0711,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0712,ProductNode0713,ProductNode0714,ProductNode0715,ProductNode0716,ProductNode0717,ProductNode0718,ProductNode0719,ProductNode0720,ProductNode0721,ProductNode0722,ProductNode0723,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0134,ProductNode0135,ProductNode0688,ProductNode0689,ProductNode0690,ProductNode0691,ProductNode0692,ProductNode0693,ProductNode0696,ProductNode0697,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0133,ProductNode0724,ProductNode0725,ProductNode0726,ProductNode0727,ProductNode0728,ProductNode0729,ProductNode0730,ProductNode0731,ProductNode0732,ProductNode0733,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0132,ProductNode0698,ProductNode0734,ProductNode0735,ProductNode0736,ProductNode0737,ProductNode0738,ProductNode0739,ProductNode0740,ProductNode0741,ProductNode0742,ProductNode0743,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0712,ProductNode0744,ProductNode0745,ProductNode0746,ProductNode0747,ProductNode0748,ProductNode0749,ProductNode0750,ProductNode0751,ProductNode0752,ProductNode0753,ProductNode0754,maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroupsShape
#print axioms ProductColumnsShape
end AspisRefine.PinnedArithmetic
