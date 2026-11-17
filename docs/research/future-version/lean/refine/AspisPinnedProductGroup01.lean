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
def ProductGroup01Vector (j : Fin 64) : WideExact := if group j = ⟨1,by omega⟩ then ProductEqs j else 0
theorem ProductGroup01Tail64 : product_segment ProductGroup01Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup01Tail64
theorem ProductGroup01Tail63 : product_segment ProductGroup01Vector 63 1 (by omega) = ProductNode0132 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup01Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0132,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail63
theorem ProductGroup01Tail62 : product_segment ProductGroup01Vector 62 2 (by omega) = ProductNode0133 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup01Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0133,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail62
theorem ProductGroup01Tail61 : product_segment ProductGroup01Vector 61 3 (by omega) = ProductNode0134 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup01Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0134,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail61
theorem ProductGroup01Tail60 : product_segment ProductGroup01Vector 60 4 (by omega) = ProductNode0135 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup01Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0135,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail60
theorem ProductGroup01Tail59 : product_segment ProductGroup01Vector 59 5 (by omega) = ProductNode0136 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup01Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0136,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail59
theorem ProductGroup01Tail58 : product_segment ProductGroup01Vector 58 6 (by omega) = ProductNode0137 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup01Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0137,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail58
theorem ProductGroup01Tail57 : product_segment ProductGroup01Vector 57 7 (by omega) = ProductNode0138 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup01Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0138,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail57
theorem ProductGroup01Tail56 : product_segment ProductGroup01Vector 56 8 (by omega) = ProductNode0139 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup01Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0139,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail56
theorem ProductGroup01Tail55 : product_segment ProductGroup01Vector 55 9 (by omega) = ProductNode0140 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup01Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0140,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail55
theorem ProductGroup01Tail54 : product_segment ProductGroup01Vector 54 10 (by omega) = ProductNode0141 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup01Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0141,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail54
theorem ProductGroup01Tail53 : product_segment ProductGroup01Vector 53 11 (by omega) = ProductNode0142 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup01Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0142,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail53
theorem ProductGroup01Tail52 : product_segment ProductGroup01Vector 52 12 (by omega) = ProductNode0143 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup01Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0143,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail52
theorem ProductGroup01Tail51 : product_segment ProductGroup01Vector 51 13 (by omega) = ProductNode0144 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup01Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0144,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail51
theorem ProductGroup01Tail50 : product_segment ProductGroup01Vector 50 14 (by omega) = ProductNode0145 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup01Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0145,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail50
theorem ProductGroup01Tail49 : product_segment ProductGroup01Vector 49 15 (by omega) = ProductNode0146 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup01Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0146,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail49
theorem ProductGroup01Tail48 : product_segment ProductGroup01Vector 48 16 (by omega) = ProductNode0147 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup01Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0147,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail48
theorem ProductGroup01Tail47 : product_segment ProductGroup01Vector 47 17 (by omega) = ProductNode0148 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup01Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0148,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail47
theorem ProductGroup01Tail46 : product_segment ProductGroup01Vector 46 18 (by omega) = ProductNode0149 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup01Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0149,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail46
theorem ProductGroup01Tail45 : product_segment ProductGroup01Vector 45 19 (by omega) = ProductNode0150 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup01Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0150,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail45
theorem ProductGroup01Tail44 : product_segment ProductGroup01Vector 44 20 (by omega) = ProductNode0151 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup01Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0151,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail44
theorem ProductGroup01Tail43 : product_segment ProductGroup01Vector 43 21 (by omega) = ProductNode0152 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup01Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0152,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail43
theorem ProductGroup01Tail42 : product_segment ProductGroup01Vector 42 22 (by omega) = ProductNode0153 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup01Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0153,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail42
theorem ProductGroup01Tail41 : product_segment ProductGroup01Vector 41 23 (by omega) = ProductNode0154 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup01Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0154,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail41
theorem ProductGroup01Tail40 : product_segment ProductGroup01Vector 40 24 (by omega) = ProductNode0155 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup01Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0155,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail40
theorem ProductGroup01Tail39 : product_segment ProductGroup01Vector 39 25 (by omega) = ProductNode0156 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup01Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0156,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail39
theorem ProductGroup01Tail38 : product_segment ProductGroup01Vector 38 26 (by omega) = ProductNode0157 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup01Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0157,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail38
theorem ProductGroup01Tail37 : product_segment ProductGroup01Vector 37 27 (by omega) = ProductNode0158 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup01Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0158,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail37
theorem ProductGroup01Tail36 : product_segment ProductGroup01Vector 36 28 (by omega) = ProductNode0159 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup01Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0159,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail36
theorem ProductGroup01Tail35 : product_segment ProductGroup01Vector 35 29 (by omega) = ProductNode0160 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup01Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0160,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail35
theorem ProductGroup01Tail34 : product_segment ProductGroup01Vector 34 30 (by omega) = ProductNode0161 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup01Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0161,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail34
theorem ProductGroup01Tail33 : product_segment ProductGroup01Vector 33 31 (by omega) = ProductNode0162 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup01Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0162,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail33
theorem ProductGroup01Tail32 : product_segment ProductGroup01Vector 32 32 (by omega) = ProductNode0163 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup01Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0163,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail32
theorem ProductGroup01Tail31 : product_segment ProductGroup01Vector 31 33 (by omega) = ProductNode0164 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup01Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0164,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail31
theorem ProductGroup01Tail30 : product_segment ProductGroup01Vector 30 34 (by omega) = ProductNode0165 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup01Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0165,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail30
theorem ProductGroup01Tail29 : product_segment ProductGroup01Vector 29 35 (by omega) = ProductNode0166 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup01Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0166,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail29
theorem ProductGroup01Tail28 : product_segment ProductGroup01Vector 28 36 (by omega) = ProductNode0167 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup01Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0167,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail28
theorem ProductGroup01Tail27 : product_segment ProductGroup01Vector 27 37 (by omega) = ProductNode0168 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup01Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0168,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail27
theorem ProductGroup01Tail26 : product_segment ProductGroup01Vector 26 38 (by omega) = ProductNode0169 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup01Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0169,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail26
theorem ProductGroup01Tail25 : product_segment ProductGroup01Vector 25 39 (by omega) = ProductNode0170 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup01Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0170,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail25
theorem ProductGroup01Tail24 : product_segment ProductGroup01Vector 24 40 (by omega) = ProductNode0171 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup01Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0171,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail24
theorem ProductGroup01Tail23 : product_segment ProductGroup01Vector 23 41 (by omega) = ProductNode0172 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup01Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0172,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail23
theorem ProductGroup01Tail22 : product_segment ProductGroup01Vector 22 42 (by omega) = ProductNode0173 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup01Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0173,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail22
theorem ProductGroup01Tail21 : product_segment ProductGroup01Vector 21 43 (by omega) = ProductNode0174 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup01Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0174,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail21
theorem ProductGroup01Tail20 : product_segment ProductGroup01Vector 20 44 (by omega) = ProductNode0175 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup01Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0175,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail20
theorem ProductGroup01Tail19 : product_segment ProductGroup01Vector 19 45 (by omega) = ProductNode0176 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup01Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0176,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail19
theorem ProductGroup01Tail18 : product_segment ProductGroup01Vector 18 46 (by omega) = ProductNode0177 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup01Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0177,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail18
theorem ProductGroup01Tail17 : product_segment ProductGroup01Vector 17 47 (by omega) = ProductNode0178 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup01Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0178,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail17
theorem ProductGroup01Tail16 : product_segment ProductGroup01Vector 16 48 (by omega) = ProductNode0179 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup01Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0179,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail16
theorem ProductGroup01Tail15 : product_segment ProductGroup01Vector 15 49 (by omega) = ProductNode0180 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup01Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0180,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail15
theorem ProductGroup01Tail14 : product_segment ProductGroup01Vector 14 50 (by omega) = ProductNode0181 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup01Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0181,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail14
theorem ProductGroup01Tail13 : product_segment ProductGroup01Vector 13 51 (by omega) = ProductNode0182 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup01Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0182,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail13
theorem ProductGroup01Tail12 : product_segment ProductGroup01Vector 12 52 (by omega) = ProductNode0183 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup01Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0183,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail12
theorem ProductGroup01Tail11 : product_segment ProductGroup01Vector 11 53 (by omega) = ProductNode0184 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup01Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0184,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail11
theorem ProductGroup01Tail10 : product_segment ProductGroup01Vector 10 54 (by omega) = ProductNode0185 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup01Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0185,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail10
theorem ProductGroup01Tail09 : product_segment ProductGroup01Vector 9 55 (by omega) = ProductNode0186 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup01Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0186,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail09
theorem ProductGroup01Tail08 : product_segment ProductGroup01Vector 8 56 (by omega) = ProductNode0187 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup01Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0187,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail08
theorem ProductGroup01Tail07 : product_segment ProductGroup01Vector 7 57 (by omega) = ProductNode0188 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup01Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0188,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail07
theorem ProductGroup01Tail06 : product_segment ProductGroup01Vector 6 58 (by omega) = ProductNode0189 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup01Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0189,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail06
theorem ProductGroup01Tail05 : product_segment ProductGroup01Vector 5 59 (by omega) = ProductNode0190 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup01Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0190,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail05
theorem ProductGroup01Tail04 : product_segment ProductGroup01Vector 4 60 (by omega) = ProductNode0191 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup01Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0191,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail04
theorem ProductGroup01Tail03 : product_segment ProductGroup01Vector 3 61 (by omega) = ProductNode0192 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup01Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0192,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail03
theorem ProductGroup01Tail02 : product_segment ProductGroup01Vector 2 62 (by omega) = ProductNode0193 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup01Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0193,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail02
theorem ProductGroup01Tail01 : product_segment ProductGroup01Vector 1 63 (by omega) = ProductNode0196 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup01Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0196,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail01
theorem ProductGroup01Tail00 : product_segment ProductGroup01Vector 0 64 (by omega) = ProductNode0197 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup01Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup01Vector,ProductEqs,ProductNode0197,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup01Tail00
end AspisRefine.PinnedArithmetic
