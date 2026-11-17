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
def ProductGroup07Vector (j : Fin 64) : WideExact := if group j = ⟨7,by omega⟩ then ProductEqs j else 0
theorem ProductGroup07Tail64 : product_segment ProductGroup07Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup07Tail64
theorem ProductGroup07Tail63 : product_segment ProductGroup07Vector 63 1 (by omega) = ProductNode0429 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup07Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0429,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail63
theorem ProductGroup07Tail62 : product_segment ProductGroup07Vector 62 2 (by omega) = ProductNode0430 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup07Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0430,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail62
theorem ProductGroup07Tail61 : product_segment ProductGroup07Vector 61 3 (by omega) = ProductNode0431 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup07Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0431,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail61
theorem ProductGroup07Tail60 : product_segment ProductGroup07Vector 60 4 (by omega) = ProductNode0432 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup07Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0432,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail60
theorem ProductGroup07Tail59 : product_segment ProductGroup07Vector 59 5 (by omega) = ProductNode0433 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup07Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0433,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail59
theorem ProductGroup07Tail58 : product_segment ProductGroup07Vector 58 6 (by omega) = ProductNode0434 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup07Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0434,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail58
theorem ProductGroup07Tail57 : product_segment ProductGroup07Vector 57 7 (by omega) = ProductNode0435 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup07Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0435,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail57
theorem ProductGroup07Tail56 : product_segment ProductGroup07Vector 56 8 (by omega) = ProductNode0436 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup07Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0436,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail56
theorem ProductGroup07Tail55 : product_segment ProductGroup07Vector 55 9 (by omega) = ProductNode0437 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup07Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0437,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail55
theorem ProductGroup07Tail54 : product_segment ProductGroup07Vector 54 10 (by omega) = ProductNode0438 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup07Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0438,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail54
theorem ProductGroup07Tail53 : product_segment ProductGroup07Vector 53 11 (by omega) = ProductNode0439 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup07Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0439,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail53
theorem ProductGroup07Tail52 : product_segment ProductGroup07Vector 52 12 (by omega) = ProductNode0440 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup07Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0440,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail52
theorem ProductGroup07Tail51 : product_segment ProductGroup07Vector 51 13 (by omega) = ProductNode0441 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup07Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0441,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail51
theorem ProductGroup07Tail50 : product_segment ProductGroup07Vector 50 14 (by omega) = ProductNode0442 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup07Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0442,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail50
theorem ProductGroup07Tail49 : product_segment ProductGroup07Vector 49 15 (by omega) = ProductNode0443 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup07Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0443,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail49
theorem ProductGroup07Tail48 : product_segment ProductGroup07Vector 48 16 (by omega) = ProductNode0444 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup07Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0444,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail48
theorem ProductGroup07Tail47 : product_segment ProductGroup07Vector 47 17 (by omega) = ProductNode0445 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup07Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0445,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail47
theorem ProductGroup07Tail46 : product_segment ProductGroup07Vector 46 18 (by omega) = ProductNode0446 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup07Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0446,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail46
theorem ProductGroup07Tail45 : product_segment ProductGroup07Vector 45 19 (by omega) = ProductNode0447 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup07Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0447,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail45
theorem ProductGroup07Tail44 : product_segment ProductGroup07Vector 44 20 (by omega) = ProductNode0448 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup07Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0448,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail44
theorem ProductGroup07Tail43 : product_segment ProductGroup07Vector 43 21 (by omega) = ProductNode0449 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup07Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0449,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail43
theorem ProductGroup07Tail42 : product_segment ProductGroup07Vector 42 22 (by omega) = ProductNode0450 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup07Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0450,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail42
theorem ProductGroup07Tail41 : product_segment ProductGroup07Vector 41 23 (by omega) = ProductNode0451 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup07Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0451,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail41
theorem ProductGroup07Tail40 : product_segment ProductGroup07Vector 40 24 (by omega) = ProductNode0452 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup07Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0452,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail40
theorem ProductGroup07Tail39 : product_segment ProductGroup07Vector 39 25 (by omega) = ProductNode0453 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup07Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0453,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail39
theorem ProductGroup07Tail38 : product_segment ProductGroup07Vector 38 26 (by omega) = ProductNode0454 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup07Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0454,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail38
theorem ProductGroup07Tail37 : product_segment ProductGroup07Vector 37 27 (by omega) = ProductNode0455 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup07Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0455,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail37
theorem ProductGroup07Tail36 : product_segment ProductGroup07Vector 36 28 (by omega) = ProductNode0456 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup07Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0456,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail36
theorem ProductGroup07Tail35 : product_segment ProductGroup07Vector 35 29 (by omega) = ProductNode0457 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup07Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0457,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail35
theorem ProductGroup07Tail34 : product_segment ProductGroup07Vector 34 30 (by omega) = ProductNode0458 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup07Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0458,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail34
theorem ProductGroup07Tail33 : product_segment ProductGroup07Vector 33 31 (by omega) = ProductNode0459 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup07Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0459,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail33
theorem ProductGroup07Tail32 : product_segment ProductGroup07Vector 32 32 (by omega) = ProductNode0460 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup07Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0460,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail32
theorem ProductGroup07Tail31 : product_segment ProductGroup07Vector 31 33 (by omega) = ProductNode0461 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup07Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0461,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail31
theorem ProductGroup07Tail30 : product_segment ProductGroup07Vector 30 34 (by omega) = ProductNode0462 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup07Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0462,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail30
theorem ProductGroup07Tail29 : product_segment ProductGroup07Vector 29 35 (by omega) = ProductNode0463 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup07Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0463,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail29
theorem ProductGroup07Tail28 : product_segment ProductGroup07Vector 28 36 (by omega) = ProductNode0464 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup07Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0464,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail28
theorem ProductGroup07Tail27 : product_segment ProductGroup07Vector 27 37 (by omega) = ProductNode0465 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup07Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0465,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail27
theorem ProductGroup07Tail26 : product_segment ProductGroup07Vector 26 38 (by omega) = ProductNode0466 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup07Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0466,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail26
theorem ProductGroup07Tail25 : product_segment ProductGroup07Vector 25 39 (by omega) = ProductNode0467 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup07Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0467,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail25
theorem ProductGroup07Tail24 : product_segment ProductGroup07Vector 24 40 (by omega) = ProductNode0468 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup07Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0468,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail24
theorem ProductGroup07Tail23 : product_segment ProductGroup07Vector 23 41 (by omega) = ProductNode0469 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup07Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0469,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail23
theorem ProductGroup07Tail22 : product_segment ProductGroup07Vector 22 42 (by omega) = ProductNode0470 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup07Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0470,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail22
theorem ProductGroup07Tail21 : product_segment ProductGroup07Vector 21 43 (by omega) = ProductNode0471 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup07Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0471,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail21
theorem ProductGroup07Tail20 : product_segment ProductGroup07Vector 20 44 (by omega) = ProductNode0472 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup07Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0472,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail20
theorem ProductGroup07Tail19 : product_segment ProductGroup07Vector 19 45 (by omega) = ProductNode0473 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup07Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0473,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail19
theorem ProductGroup07Tail18 : product_segment ProductGroup07Vector 18 46 (by omega) = ProductNode0474 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup07Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0474,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail18
theorem ProductGroup07Tail17 : product_segment ProductGroup07Vector 17 47 (by omega) = ProductNode0475 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup07Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0475,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail17
theorem ProductGroup07Tail16 : product_segment ProductGroup07Vector 16 48 (by omega) = ProductNode0476 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup07Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0476,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail16
theorem ProductGroup07Tail15 : product_segment ProductGroup07Vector 15 49 (by omega) = ProductNode0477 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup07Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0477,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail15
theorem ProductGroup07Tail14 : product_segment ProductGroup07Vector 14 50 (by omega) = ProductNode0478 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup07Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0478,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail14
theorem ProductGroup07Tail13 : product_segment ProductGroup07Vector 13 51 (by omega) = ProductNode0479 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup07Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0479,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail13
theorem ProductGroup07Tail12 : product_segment ProductGroup07Vector 12 52 (by omega) = ProductNode0480 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup07Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0480,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail12
theorem ProductGroup07Tail11 : product_segment ProductGroup07Vector 11 53 (by omega) = ProductNode0481 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup07Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0481,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail11
theorem ProductGroup07Tail10 : product_segment ProductGroup07Vector 10 54 (by omega) = ProductNode0482 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup07Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0482,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail10
theorem ProductGroup07Tail09 : product_segment ProductGroup07Vector 9 55 (by omega) = ProductNode0483 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup07Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0483,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail09
theorem ProductGroup07Tail08 : product_segment ProductGroup07Vector 8 56 (by omega) = ProductNode0484 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup07Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0484,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail08
theorem ProductGroup07Tail07 : product_segment ProductGroup07Vector 7 57 (by omega) = ProductNode0485 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup07Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0485,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail07
theorem ProductGroup07Tail06 : product_segment ProductGroup07Vector 6 58 (by omega) = ProductNode0486 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup07Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0486,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail06
theorem ProductGroup07Tail05 : product_segment ProductGroup07Vector 5 59 (by omega) = ProductNode0487 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup07Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0487,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail05
theorem ProductGroup07Tail04 : product_segment ProductGroup07Vector 4 60 (by omega) = ProductNode0488 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup07Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0488,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail04
theorem ProductGroup07Tail03 : product_segment ProductGroup07Vector 3 61 (by omega) = ProductNode0489 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup07Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0489,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail03
theorem ProductGroup07Tail02 : product_segment ProductGroup07Vector 2 62 (by omega) = ProductNode0490 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup07Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0490,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail02
theorem ProductGroup07Tail01 : product_segment ProductGroup07Vector 1 63 (by omega) = ProductNode0491 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup07Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0491,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail01
theorem ProductGroup07Tail00 : product_segment ProductGroup07Vector 0 64 (by omega) = ProductNode0492 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup07Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup07Vector,ProductEqs,ProductNode0492,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup07Tail00
end AspisRefine.PinnedArithmetic
