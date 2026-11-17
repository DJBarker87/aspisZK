import AspisPinnedProductEqs
import AspisPinnedProductSegments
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
def ProductGroup11Vector (j : Fin 64) : WideExact := if group j = ⟨11,by omega⟩ then ProductEqs j else 0
theorem ProductGroup11Tail64 : product_segment ProductGroup11Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup11Tail64
theorem ProductGroup11Tail63 : product_segment ProductGroup11Vector 63 1 (by omega) = ProductNode0132 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup11Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0132,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail63
theorem ProductGroup11Tail62 : product_segment ProductGroup11Vector 62 2 (by omega) = ProductNode0133 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup11Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0133,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail62
theorem ProductGroup11Tail61 : product_segment ProductGroup11Vector 61 3 (by omega) = ProductNode0134 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup11Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0134,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail61
theorem ProductGroup11Tail60 : product_segment ProductGroup11Vector 60 4 (by omega) = ProductNode0135 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup11Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0135,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail60
theorem ProductGroup11Tail59 : product_segment ProductGroup11Vector 59 5 (by omega) = ProductNode0136 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup11Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0136,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail59
theorem ProductGroup11Tail58 : product_segment ProductGroup11Vector 58 6 (by omega) = ProductNode0137 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup11Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0137,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail58
theorem ProductGroup11Tail57 : product_segment ProductGroup11Vector 57 7 (by omega) = ProductNode0138 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup11Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0138,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail57
theorem ProductGroup11Tail56 : product_segment ProductGroup11Vector 56 8 (by omega) = ProductNode0139 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup11Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0139,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail56
theorem ProductGroup11Tail55 : product_segment ProductGroup11Vector 55 9 (by omega) = ProductNode0140 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup11Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0140,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail55
theorem ProductGroup11Tail54 : product_segment ProductGroup11Vector 54 10 (by omega) = ProductNode0141 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup11Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0141,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail54
theorem ProductGroup11Tail53 : product_segment ProductGroup11Vector 53 11 (by omega) = ProductNode0142 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup11Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0142,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail53
theorem ProductGroup11Tail52 : product_segment ProductGroup11Vector 52 12 (by omega) = ProductNode0143 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup11Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0143,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail52
theorem ProductGroup11Tail51 : product_segment ProductGroup11Vector 51 13 (by omega) = ProductNode0144 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup11Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0144,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail51
theorem ProductGroup11Tail50 : product_segment ProductGroup11Vector 50 14 (by omega) = ProductNode0145 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup11Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0145,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail50
theorem ProductGroup11Tail49 : product_segment ProductGroup11Vector 49 15 (by omega) = ProductNode0146 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup11Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0146,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail49
theorem ProductGroup11Tail48 : product_segment ProductGroup11Vector 48 16 (by omega) = ProductNode0639 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup11Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0639,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail48
theorem ProductGroup11Tail47 : product_segment ProductGroup11Vector 47 17 (by omega) = ProductNode0640 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup11Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0640,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail47
theorem ProductGroup11Tail46 : product_segment ProductGroup11Vector 46 18 (by omega) = ProductNode0641 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup11Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0641,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail46
theorem ProductGroup11Tail45 : product_segment ProductGroup11Vector 45 19 (by omega) = ProductNode0642 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup11Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0642,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail45
theorem ProductGroup11Tail44 : product_segment ProductGroup11Vector 44 20 (by omega) = ProductNode0643 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup11Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0643,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail44
theorem ProductGroup11Tail43 : product_segment ProductGroup11Vector 43 21 (by omega) = ProductNode0644 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup11Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0644,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail43
theorem ProductGroup11Tail42 : product_segment ProductGroup11Vector 42 22 (by omega) = ProductNode0645 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup11Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0645,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail42
theorem ProductGroup11Tail41 : product_segment ProductGroup11Vector 41 23 (by omega) = ProductNode0646 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup11Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0646,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail41
theorem ProductGroup11Tail40 : product_segment ProductGroup11Vector 40 24 (by omega) = ProductNode0647 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup11Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0647,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail40
theorem ProductGroup11Tail39 : product_segment ProductGroup11Vector 39 25 (by omega) = ProductNode0648 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup11Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0648,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail39
theorem ProductGroup11Tail38 : product_segment ProductGroup11Vector 38 26 (by omega) = ProductNode0649 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup11Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0649,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail38
theorem ProductGroup11Tail37 : product_segment ProductGroup11Vector 37 27 (by omega) = ProductNode0650 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup11Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0650,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail37
theorem ProductGroup11Tail36 : product_segment ProductGroup11Vector 36 28 (by omega) = ProductNode0651 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup11Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0651,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail36
theorem ProductGroup11Tail35 : product_segment ProductGroup11Vector 35 29 (by omega) = ProductNode0652 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup11Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0652,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail35
theorem ProductGroup11Tail34 : product_segment ProductGroup11Vector 34 30 (by omega) = ProductNode0653 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup11Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0653,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail34
theorem ProductGroup11Tail33 : product_segment ProductGroup11Vector 33 31 (by omega) = ProductNode0654 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup11Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0654,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail33
theorem ProductGroup11Tail32 : product_segment ProductGroup11Vector 32 32 (by omega) = ProductNode0655 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup11Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0655,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail32
theorem ProductGroup11Tail31 : product_segment ProductGroup11Vector 31 33 (by omega) = ProductNode0656 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup11Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0656,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail31
theorem ProductGroup11Tail30 : product_segment ProductGroup11Vector 30 34 (by omega) = ProductNode0657 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup11Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0657,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail30
theorem ProductGroup11Tail29 : product_segment ProductGroup11Vector 29 35 (by omega) = ProductNode0658 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup11Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0658,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail29
theorem ProductGroup11Tail28 : product_segment ProductGroup11Vector 28 36 (by omega) = ProductNode0659 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup11Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0659,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail28
theorem ProductGroup11Tail27 : product_segment ProductGroup11Vector 27 37 (by omega) = ProductNode0660 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup11Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0660,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail27
theorem ProductGroup11Tail26 : product_segment ProductGroup11Vector 26 38 (by omega) = ProductNode0661 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup11Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0661,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail26
theorem ProductGroup11Tail25 : product_segment ProductGroup11Vector 25 39 (by omega) = ProductNode0662 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup11Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0662,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail25
theorem ProductGroup11Tail24 : product_segment ProductGroup11Vector 24 40 (by omega) = ProductNode0663 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup11Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0663,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail24
theorem ProductGroup11Tail23 : product_segment ProductGroup11Vector 23 41 (by omega) = ProductNode0664 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup11Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0664,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail23
theorem ProductGroup11Tail22 : product_segment ProductGroup11Vector 22 42 (by omega) = ProductNode0665 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup11Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0665,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail22
theorem ProductGroup11Tail21 : product_segment ProductGroup11Vector 21 43 (by omega) = ProductNode0666 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup11Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0666,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail21
theorem ProductGroup11Tail20 : product_segment ProductGroup11Vector 20 44 (by omega) = ProductNode0667 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup11Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0667,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail20
theorem ProductGroup11Tail19 : product_segment ProductGroup11Vector 19 45 (by omega) = ProductNode0668 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup11Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0668,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail19
theorem ProductGroup11Tail18 : product_segment ProductGroup11Vector 18 46 (by omega) = ProductNode0669 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup11Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0669,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail18
theorem ProductGroup11Tail17 : product_segment ProductGroup11Vector 17 47 (by omega) = ProductNode0670 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup11Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0670,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail17
theorem ProductGroup11Tail16 : product_segment ProductGroup11Vector 16 48 (by omega) = ProductNode0671 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup11Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0671,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail16
theorem ProductGroup11Tail15 : product_segment ProductGroup11Vector 15 49 (by omega) = ProductNode0672 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup11Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0672,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail15
theorem ProductGroup11Tail14 : product_segment ProductGroup11Vector 14 50 (by omega) = ProductNode0673 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup11Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0673,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail14
theorem ProductGroup11Tail13 : product_segment ProductGroup11Vector 13 51 (by omega) = ProductNode0674 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup11Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0674,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail13
theorem ProductGroup11Tail12 : product_segment ProductGroup11Vector 12 52 (by omega) = ProductNode0675 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup11Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0675,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail12
theorem ProductGroup11Tail11 : product_segment ProductGroup11Vector 11 53 (by omega) = ProductNode0676 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup11Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0676,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail11
theorem ProductGroup11Tail10 : product_segment ProductGroup11Vector 10 54 (by omega) = ProductNode0677 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup11Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0677,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail10
theorem ProductGroup11Tail09 : product_segment ProductGroup11Vector 9 55 (by omega) = ProductNode0678 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup11Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0678,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail09
theorem ProductGroup11Tail08 : product_segment ProductGroup11Vector 8 56 (by omega) = ProductNode0679 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup11Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0679,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail08
theorem ProductGroup11Tail07 : product_segment ProductGroup11Vector 7 57 (by omega) = ProductNode0680 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup11Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0680,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail07
theorem ProductGroup11Tail06 : product_segment ProductGroup11Vector 6 58 (by omega) = ProductNode0681 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup11Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0681,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail06
theorem ProductGroup11Tail05 : product_segment ProductGroup11Vector 5 59 (by omega) = ProductNode0682 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup11Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0682,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail05
theorem ProductGroup11Tail04 : product_segment ProductGroup11Vector 4 60 (by omega) = ProductNode0683 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup11Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0683,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail04
theorem ProductGroup11Tail03 : product_segment ProductGroup11Vector 3 61 (by omega) = ProductNode0684 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup11Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0684,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail03
theorem ProductGroup11Tail02 : product_segment ProductGroup11Vector 2 62 (by omega) = ProductNode0685 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup11Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0685,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail02
theorem ProductGroup11Tail01 : product_segment ProductGroup11Vector 1 63 (by omega) = ProductNode0686 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup11Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0686,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail01
theorem ProductGroup11Tail00 : product_segment ProductGroup11Vector 0 64 (by omega) = ProductNode0687 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup11Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup11Vector,ProductEqs,ProductNode0687,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup11Tail00
end AspisRefine.PinnedArithmetic
