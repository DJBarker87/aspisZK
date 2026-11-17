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
def ProductGroup05Vector (j : Fin 64) : WideExact := if group j = ⟨5,by omega⟩ then ProductEqs j else 0
theorem ProductGroup05Tail64 : product_segment ProductGroup05Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup05Tail64
theorem ProductGroup05Tail63 : product_segment ProductGroup05Vector 63 1 (by omega) = ProductNode0132 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup05Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0132,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail63
theorem ProductGroup05Tail62 : product_segment ProductGroup05Vector 62 2 (by omega) = ProductNode0133 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup05Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0133,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail62
theorem ProductGroup05Tail61 : product_segment ProductGroup05Vector 61 3 (by omega) = ProductNode0134 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup05Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0134,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail61
theorem ProductGroup05Tail60 : product_segment ProductGroup05Vector 60 4 (by omega) = ProductNode0135 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup05Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0135,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail60
theorem ProductGroup05Tail59 : product_segment ProductGroup05Vector 59 5 (by omega) = ProductNode0136 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup05Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0136,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail59
theorem ProductGroup05Tail58 : product_segment ProductGroup05Vector 58 6 (by omega) = ProductNode0310 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup05Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0310,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail58
theorem ProductGroup05Tail57 : product_segment ProductGroup05Vector 57 7 (by omega) = ProductNode0311 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup05Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0311,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail57
theorem ProductGroup05Tail56 : product_segment ProductGroup05Vector 56 8 (by omega) = ProductNode0312 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup05Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0312,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail56
theorem ProductGroup05Tail55 : product_segment ProductGroup05Vector 55 9 (by omega) = ProductNode0313 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup05Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0313,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail55
theorem ProductGroup05Tail54 : product_segment ProductGroup05Vector 54 10 (by omega) = ProductNode0314 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup05Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0314,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail54
theorem ProductGroup05Tail53 : product_segment ProductGroup05Vector 53 11 (by omega) = ProductNode0315 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup05Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0315,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail53
theorem ProductGroup05Tail52 : product_segment ProductGroup05Vector 52 12 (by omega) = ProductNode0316 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup05Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0316,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail52
theorem ProductGroup05Tail51 : product_segment ProductGroup05Vector 51 13 (by omega) = ProductNode0317 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup05Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0317,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail51
theorem ProductGroup05Tail50 : product_segment ProductGroup05Vector 50 14 (by omega) = ProductNode0318 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup05Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0318,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail50
theorem ProductGroup05Tail49 : product_segment ProductGroup05Vector 49 15 (by omega) = ProductNode0319 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup05Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0319,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail49
theorem ProductGroup05Tail48 : product_segment ProductGroup05Vector 48 16 (by omega) = ProductNode0320 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup05Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0320,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail48
theorem ProductGroup05Tail47 : product_segment ProductGroup05Vector 47 17 (by omega) = ProductNode0321 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup05Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0321,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail47
theorem ProductGroup05Tail46 : product_segment ProductGroup05Vector 46 18 (by omega) = ProductNode0322 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup05Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0322,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail46
theorem ProductGroup05Tail45 : product_segment ProductGroup05Vector 45 19 (by omega) = ProductNode0323 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup05Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0323,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail45
theorem ProductGroup05Tail44 : product_segment ProductGroup05Vector 44 20 (by omega) = ProductNode0324 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup05Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0324,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail44
theorem ProductGroup05Tail43 : product_segment ProductGroup05Vector 43 21 (by omega) = ProductNode0325 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup05Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0325,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail43
theorem ProductGroup05Tail42 : product_segment ProductGroup05Vector 42 22 (by omega) = ProductNode0326 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup05Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0326,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail42
theorem ProductGroup05Tail41 : product_segment ProductGroup05Vector 41 23 (by omega) = ProductNode0327 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup05Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0327,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail41
theorem ProductGroup05Tail40 : product_segment ProductGroup05Vector 40 24 (by omega) = ProductNode0328 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup05Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0328,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail40
theorem ProductGroup05Tail39 : product_segment ProductGroup05Vector 39 25 (by omega) = ProductNode0329 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup05Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0329,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail39
theorem ProductGroup05Tail38 : product_segment ProductGroup05Vector 38 26 (by omega) = ProductNode0330 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup05Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0330,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail38
theorem ProductGroup05Tail37 : product_segment ProductGroup05Vector 37 27 (by omega) = ProductNode0331 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup05Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0331,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail37
theorem ProductGroup05Tail36 : product_segment ProductGroup05Vector 36 28 (by omega) = ProductNode0332 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup05Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0332,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail36
theorem ProductGroup05Tail35 : product_segment ProductGroup05Vector 35 29 (by omega) = ProductNode0333 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup05Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0333,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail35
theorem ProductGroup05Tail34 : product_segment ProductGroup05Vector 34 30 (by omega) = ProductNode0334 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup05Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0334,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail34
theorem ProductGroup05Tail33 : product_segment ProductGroup05Vector 33 31 (by omega) = ProductNode0335 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup05Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0335,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail33
theorem ProductGroup05Tail32 : product_segment ProductGroup05Vector 32 32 (by omega) = ProductNode0336 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup05Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0336,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail32
theorem ProductGroup05Tail31 : product_segment ProductGroup05Vector 31 33 (by omega) = ProductNode0337 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup05Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0337,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail31
theorem ProductGroup05Tail30 : product_segment ProductGroup05Vector 30 34 (by omega) = ProductNode0338 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup05Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0338,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail30
theorem ProductGroup05Tail29 : product_segment ProductGroup05Vector 29 35 (by omega) = ProductNode0339 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup05Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0339,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail29
theorem ProductGroup05Tail28 : product_segment ProductGroup05Vector 28 36 (by omega) = ProductNode0340 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup05Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0340,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail28
theorem ProductGroup05Tail27 : product_segment ProductGroup05Vector 27 37 (by omega) = ProductNode0341 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup05Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0341,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail27
theorem ProductGroup05Tail26 : product_segment ProductGroup05Vector 26 38 (by omega) = ProductNode0342 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup05Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0342,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail26
theorem ProductGroup05Tail25 : product_segment ProductGroup05Vector 25 39 (by omega) = ProductNode0343 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup05Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0343,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail25
theorem ProductGroup05Tail24 : product_segment ProductGroup05Vector 24 40 (by omega) = ProductNode0344 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup05Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0344,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail24
theorem ProductGroup05Tail23 : product_segment ProductGroup05Vector 23 41 (by omega) = ProductNode0345 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup05Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0345,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail23
theorem ProductGroup05Tail22 : product_segment ProductGroup05Vector 22 42 (by omega) = ProductNode0346 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup05Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0346,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail22
theorem ProductGroup05Tail21 : product_segment ProductGroup05Vector 21 43 (by omega) = ProductNode0347 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup05Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0347,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail21
theorem ProductGroup05Tail20 : product_segment ProductGroup05Vector 20 44 (by omega) = ProductNode0348 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup05Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0348,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail20
theorem ProductGroup05Tail19 : product_segment ProductGroup05Vector 19 45 (by omega) = ProductNode0349 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup05Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0349,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail19
theorem ProductGroup05Tail18 : product_segment ProductGroup05Vector 18 46 (by omega) = ProductNode0350 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup05Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0350,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail18
theorem ProductGroup05Tail17 : product_segment ProductGroup05Vector 17 47 (by omega) = ProductNode0351 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup05Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0351,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail17
theorem ProductGroup05Tail16 : product_segment ProductGroup05Vector 16 48 (by omega) = ProductNode0352 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup05Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0352,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail16
theorem ProductGroup05Tail15 : product_segment ProductGroup05Vector 15 49 (by omega) = ProductNode0353 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup05Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0353,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail15
theorem ProductGroup05Tail14 : product_segment ProductGroup05Vector 14 50 (by omega) = ProductNode0354 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup05Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0354,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail14
theorem ProductGroup05Tail13 : product_segment ProductGroup05Vector 13 51 (by omega) = ProductNode0355 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup05Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0355,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail13
theorem ProductGroup05Tail12 : product_segment ProductGroup05Vector 12 52 (by omega) = ProductNode0356 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup05Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0356,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail12
theorem ProductGroup05Tail11 : product_segment ProductGroup05Vector 11 53 (by omega) = ProductNode0357 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup05Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0357,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail11
theorem ProductGroup05Tail10 : product_segment ProductGroup05Vector 10 54 (by omega) = ProductNode0358 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup05Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0358,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail10
theorem ProductGroup05Tail09 : product_segment ProductGroup05Vector 9 55 (by omega) = ProductNode0359 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup05Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0359,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail09
theorem ProductGroup05Tail08 : product_segment ProductGroup05Vector 8 56 (by omega) = ProductNode0360 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup05Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0360,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail08
theorem ProductGroup05Tail07 : product_segment ProductGroup05Vector 7 57 (by omega) = ProductNode0361 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup05Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0361,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail07
theorem ProductGroup05Tail06 : product_segment ProductGroup05Vector 6 58 (by omega) = ProductNode0362 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup05Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0362,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail06
theorem ProductGroup05Tail05 : product_segment ProductGroup05Vector 5 59 (by omega) = ProductNode0363 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup05Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0363,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail05
theorem ProductGroup05Tail04 : product_segment ProductGroup05Vector 4 60 (by omega) = ProductNode0364 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup05Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0364,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail04
theorem ProductGroup05Tail03 : product_segment ProductGroup05Vector 3 61 (by omega) = ProductNode0365 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup05Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0365,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail03
theorem ProductGroup05Tail02 : product_segment ProductGroup05Vector 2 62 (by omega) = ProductNode0366 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup05Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0366,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail02
theorem ProductGroup05Tail01 : product_segment ProductGroup05Vector 1 63 (by omega) = ProductNode0367 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup05Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0367,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail01
theorem ProductGroup05Tail00 : product_segment ProductGroup05Vector 0 64 (by omega) = ProductNode0368 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup05Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup05Vector,ProductEqs,ProductNode0368,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup05Tail00
end AspisRefine.PinnedArithmetic
