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
def ProductGroup10Vector (j : Fin 64) : WideExact := if group j = ⟨10,by omega⟩ then ProductEqs j else 0
theorem ProductGroup10Tail64 : product_segment ProductGroup10Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup10Tail64
theorem ProductGroup10Tail63 : product_segment ProductGroup10Vector 63 1 (by omega) = ProductNode0132 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup10Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0132,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail63
theorem ProductGroup10Tail62 : product_segment ProductGroup10Vector 62 2 (by omega) = ProductNode0133 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup10Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0133,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail62
theorem ProductGroup10Tail61 : product_segment ProductGroup10Vector 61 3 (by omega) = ProductNode0134 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup10Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0134,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail61
theorem ProductGroup10Tail60 : product_segment ProductGroup10Vector 60 4 (by omega) = ProductNode0135 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup10Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0135,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail60
theorem ProductGroup10Tail59 : product_segment ProductGroup10Vector 59 5 (by omega) = ProductNode0136 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup10Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0136,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail59
theorem ProductGroup10Tail58 : product_segment ProductGroup10Vector 58 6 (by omega) = ProductNode0137 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup10Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0137,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail58
theorem ProductGroup10Tail57 : product_segment ProductGroup10Vector 57 7 (by omega) = ProductNode0138 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup10Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0138,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail57
theorem ProductGroup10Tail56 : product_segment ProductGroup10Vector 56 8 (by omega) = ProductNode0139 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup10Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0139,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail56
theorem ProductGroup10Tail55 : product_segment ProductGroup10Vector 55 9 (by omega) = ProductNode0140 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup10Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0140,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail55
theorem ProductGroup10Tail54 : product_segment ProductGroup10Vector 54 10 (by omega) = ProductNode0141 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup10Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0141,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail54
theorem ProductGroup10Tail53 : product_segment ProductGroup10Vector 53 11 (by omega) = ProductNode0142 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup10Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0142,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail53
theorem ProductGroup10Tail52 : product_segment ProductGroup10Vector 52 12 (by omega) = ProductNode0143 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup10Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0143,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail52
theorem ProductGroup10Tail51 : product_segment ProductGroup10Vector 51 13 (by omega) = ProductNode0587 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup10Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0587,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail51
theorem ProductGroup10Tail50 : product_segment ProductGroup10Vector 50 14 (by omega) = ProductNode0588 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup10Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0588,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail50
theorem ProductGroup10Tail49 : product_segment ProductGroup10Vector 49 15 (by omega) = ProductNode0589 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup10Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0589,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail49
theorem ProductGroup10Tail48 : product_segment ProductGroup10Vector 48 16 (by omega) = ProductNode0590 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup10Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0590,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail48
theorem ProductGroup10Tail47 : product_segment ProductGroup10Vector 47 17 (by omega) = ProductNode0591 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup10Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0591,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail47
theorem ProductGroup10Tail46 : product_segment ProductGroup10Vector 46 18 (by omega) = ProductNode0592 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup10Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0592,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail46
theorem ProductGroup10Tail45 : product_segment ProductGroup10Vector 45 19 (by omega) = ProductNode0593 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup10Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0593,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail45
theorem ProductGroup10Tail44 : product_segment ProductGroup10Vector 44 20 (by omega) = ProductNode0594 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup10Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0594,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail44
theorem ProductGroup10Tail43 : product_segment ProductGroup10Vector 43 21 (by omega) = ProductNode0595 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup10Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0595,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail43
theorem ProductGroup10Tail42 : product_segment ProductGroup10Vector 42 22 (by omega) = ProductNode0596 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup10Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0596,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail42
theorem ProductGroup10Tail41 : product_segment ProductGroup10Vector 41 23 (by omega) = ProductNode0597 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup10Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0597,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail41
theorem ProductGroup10Tail40 : product_segment ProductGroup10Vector 40 24 (by omega) = ProductNode0598 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup10Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0598,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail40
theorem ProductGroup10Tail39 : product_segment ProductGroup10Vector 39 25 (by omega) = ProductNode0599 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup10Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0599,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail39
theorem ProductGroup10Tail38 : product_segment ProductGroup10Vector 38 26 (by omega) = ProductNode0600 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup10Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0600,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail38
theorem ProductGroup10Tail37 : product_segment ProductGroup10Vector 37 27 (by omega) = ProductNode0601 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup10Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0601,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail37
theorem ProductGroup10Tail36 : product_segment ProductGroup10Vector 36 28 (by omega) = ProductNode0602 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup10Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0602,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail36
theorem ProductGroup10Tail35 : product_segment ProductGroup10Vector 35 29 (by omega) = ProductNode0603 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup10Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0603,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail35
theorem ProductGroup10Tail34 : product_segment ProductGroup10Vector 34 30 (by omega) = ProductNode0604 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup10Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0604,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail34
theorem ProductGroup10Tail33 : product_segment ProductGroup10Vector 33 31 (by omega) = ProductNode0605 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup10Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0605,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail33
theorem ProductGroup10Tail32 : product_segment ProductGroup10Vector 32 32 (by omega) = ProductNode0606 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup10Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0606,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail32
theorem ProductGroup10Tail31 : product_segment ProductGroup10Vector 31 33 (by omega) = ProductNode0607 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup10Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0607,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail31
theorem ProductGroup10Tail30 : product_segment ProductGroup10Vector 30 34 (by omega) = ProductNode0608 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup10Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0608,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail30
theorem ProductGroup10Tail29 : product_segment ProductGroup10Vector 29 35 (by omega) = ProductNode0609 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup10Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0609,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail29
theorem ProductGroup10Tail28 : product_segment ProductGroup10Vector 28 36 (by omega) = ProductNode0610 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup10Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0610,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail28
theorem ProductGroup10Tail27 : product_segment ProductGroup10Vector 27 37 (by omega) = ProductNode0611 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup10Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0611,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail27
theorem ProductGroup10Tail26 : product_segment ProductGroup10Vector 26 38 (by omega) = ProductNode0612 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup10Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0612,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail26
theorem ProductGroup10Tail25 : product_segment ProductGroup10Vector 25 39 (by omega) = ProductNode0613 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup10Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0613,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail25
theorem ProductGroup10Tail24 : product_segment ProductGroup10Vector 24 40 (by omega) = ProductNode0614 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup10Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0614,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail24
theorem ProductGroup10Tail23 : product_segment ProductGroup10Vector 23 41 (by omega) = ProductNode0615 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup10Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0615,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail23
theorem ProductGroup10Tail22 : product_segment ProductGroup10Vector 22 42 (by omega) = ProductNode0616 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup10Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0616,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail22
theorem ProductGroup10Tail21 : product_segment ProductGroup10Vector 21 43 (by omega) = ProductNode0617 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup10Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0617,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail21
theorem ProductGroup10Tail20 : product_segment ProductGroup10Vector 20 44 (by omega) = ProductNode0618 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup10Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0618,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail20
theorem ProductGroup10Tail19 : product_segment ProductGroup10Vector 19 45 (by omega) = ProductNode0619 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup10Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0619,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail19
theorem ProductGroup10Tail18 : product_segment ProductGroup10Vector 18 46 (by omega) = ProductNode0620 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup10Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0620,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail18
theorem ProductGroup10Tail17 : product_segment ProductGroup10Vector 17 47 (by omega) = ProductNode0621 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup10Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0621,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail17
theorem ProductGroup10Tail16 : product_segment ProductGroup10Vector 16 48 (by omega) = ProductNode0622 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup10Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0622,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail16
theorem ProductGroup10Tail15 : product_segment ProductGroup10Vector 15 49 (by omega) = ProductNode0623 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup10Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0623,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail15
theorem ProductGroup10Tail14 : product_segment ProductGroup10Vector 14 50 (by omega) = ProductNode0624 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup10Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0624,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail14
theorem ProductGroup10Tail13 : product_segment ProductGroup10Vector 13 51 (by omega) = ProductNode0625 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup10Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0625,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail13
theorem ProductGroup10Tail12 : product_segment ProductGroup10Vector 12 52 (by omega) = ProductNode0626 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup10Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0626,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail12
theorem ProductGroup10Tail11 : product_segment ProductGroup10Vector 11 53 (by omega) = ProductNode0627 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup10Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0627,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail11
theorem ProductGroup10Tail10 : product_segment ProductGroup10Vector 10 54 (by omega) = ProductNode0628 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup10Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0628,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail10
theorem ProductGroup10Tail09 : product_segment ProductGroup10Vector 9 55 (by omega) = ProductNode0629 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup10Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0629,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail09
theorem ProductGroup10Tail08 : product_segment ProductGroup10Vector 8 56 (by omega) = ProductNode0630 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup10Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0630,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail08
theorem ProductGroup10Tail07 : product_segment ProductGroup10Vector 7 57 (by omega) = ProductNode0631 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup10Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0631,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail07
theorem ProductGroup10Tail06 : product_segment ProductGroup10Vector 6 58 (by omega) = ProductNode0632 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup10Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0632,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail06
theorem ProductGroup10Tail05 : product_segment ProductGroup10Vector 5 59 (by omega) = ProductNode0633 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup10Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0633,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail05
theorem ProductGroup10Tail04 : product_segment ProductGroup10Vector 4 60 (by omega) = ProductNode0634 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup10Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0634,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail04
theorem ProductGroup10Tail03 : product_segment ProductGroup10Vector 3 61 (by omega) = ProductNode0635 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup10Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0635,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail03
theorem ProductGroup10Tail02 : product_segment ProductGroup10Vector 2 62 (by omega) = ProductNode0636 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup10Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0636,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail02
theorem ProductGroup10Tail01 : product_segment ProductGroup10Vector 1 63 (by omega) = ProductNode0637 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup10Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0637,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail01
theorem ProductGroup10Tail00 : product_segment ProductGroup10Vector 0 64 (by omega) = ProductNode0638 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup10Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup10Vector,ProductEqs,ProductNode0638,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup10Tail00
end AspisRefine.PinnedArithmetic
