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
def ProductGroup06Vector (j : Fin 64) : WideExact := if group j = ⟨6,by omega⟩ then ProductEqs j else 0
theorem ProductGroup06Tail64 : product_segment ProductGroup06Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup06Tail64
theorem ProductGroup06Tail63 : product_segment ProductGroup06Vector 63 1 (by omega) = ProductNode0132 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup06Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0132,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail63
theorem ProductGroup06Tail62 : product_segment ProductGroup06Vector 62 2 (by omega) = ProductNode0133 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup06Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0133,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail62
theorem ProductGroup06Tail61 : product_segment ProductGroup06Vector 61 3 (by omega) = ProductNode0134 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup06Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0134,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail61
theorem ProductGroup06Tail60 : product_segment ProductGroup06Vector 60 4 (by omega) = ProductNode0135 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup06Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0135,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail60
theorem ProductGroup06Tail59 : product_segment ProductGroup06Vector 59 5 (by omega) = ProductNode0369 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup06Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0369,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail59
theorem ProductGroup06Tail58 : product_segment ProductGroup06Vector 58 6 (by omega) = ProductNode0370 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup06Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0370,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail58
theorem ProductGroup06Tail57 : product_segment ProductGroup06Vector 57 7 (by omega) = ProductNode0371 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup06Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0371,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail57
theorem ProductGroup06Tail56 : product_segment ProductGroup06Vector 56 8 (by omega) = ProductNode0372 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup06Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0372,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail56
theorem ProductGroup06Tail55 : product_segment ProductGroup06Vector 55 9 (by omega) = ProductNode0373 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup06Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0373,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail55
theorem ProductGroup06Tail54 : product_segment ProductGroup06Vector 54 10 (by omega) = ProductNode0374 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup06Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0374,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail54
theorem ProductGroup06Tail53 : product_segment ProductGroup06Vector 53 11 (by omega) = ProductNode0375 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup06Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0375,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail53
theorem ProductGroup06Tail52 : product_segment ProductGroup06Vector 52 12 (by omega) = ProductNode0376 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup06Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0376,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail52
theorem ProductGroup06Tail51 : product_segment ProductGroup06Vector 51 13 (by omega) = ProductNode0377 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup06Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0377,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail51
theorem ProductGroup06Tail50 : product_segment ProductGroup06Vector 50 14 (by omega) = ProductNode0378 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup06Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0378,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail50
theorem ProductGroup06Tail49 : product_segment ProductGroup06Vector 49 15 (by omega) = ProductNode0379 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup06Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0379,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail49
theorem ProductGroup06Tail48 : product_segment ProductGroup06Vector 48 16 (by omega) = ProductNode0380 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup06Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0380,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail48
theorem ProductGroup06Tail47 : product_segment ProductGroup06Vector 47 17 (by omega) = ProductNode0381 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup06Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0381,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail47
theorem ProductGroup06Tail46 : product_segment ProductGroup06Vector 46 18 (by omega) = ProductNode0382 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup06Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0382,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail46
theorem ProductGroup06Tail45 : product_segment ProductGroup06Vector 45 19 (by omega) = ProductNode0383 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup06Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0383,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail45
theorem ProductGroup06Tail44 : product_segment ProductGroup06Vector 44 20 (by omega) = ProductNode0384 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup06Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0384,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail44
theorem ProductGroup06Tail43 : product_segment ProductGroup06Vector 43 21 (by omega) = ProductNode0385 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup06Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0385,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail43
theorem ProductGroup06Tail42 : product_segment ProductGroup06Vector 42 22 (by omega) = ProductNode0386 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup06Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0386,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail42
theorem ProductGroup06Tail41 : product_segment ProductGroup06Vector 41 23 (by omega) = ProductNode0387 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup06Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0387,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail41
theorem ProductGroup06Tail40 : product_segment ProductGroup06Vector 40 24 (by omega) = ProductNode0388 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup06Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0388,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail40
theorem ProductGroup06Tail39 : product_segment ProductGroup06Vector 39 25 (by omega) = ProductNode0389 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup06Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0389,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail39
theorem ProductGroup06Tail38 : product_segment ProductGroup06Vector 38 26 (by omega) = ProductNode0390 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup06Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0390,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail38
theorem ProductGroup06Tail37 : product_segment ProductGroup06Vector 37 27 (by omega) = ProductNode0391 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup06Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0391,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail37
theorem ProductGroup06Tail36 : product_segment ProductGroup06Vector 36 28 (by omega) = ProductNode0392 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup06Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0392,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail36
theorem ProductGroup06Tail35 : product_segment ProductGroup06Vector 35 29 (by omega) = ProductNode0393 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup06Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0393,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail35
theorem ProductGroup06Tail34 : product_segment ProductGroup06Vector 34 30 (by omega) = ProductNode0394 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup06Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0394,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail34
theorem ProductGroup06Tail33 : product_segment ProductGroup06Vector 33 31 (by omega) = ProductNode0395 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup06Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0395,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail33
theorem ProductGroup06Tail32 : product_segment ProductGroup06Vector 32 32 (by omega) = ProductNode0396 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup06Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0396,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail32
theorem ProductGroup06Tail31 : product_segment ProductGroup06Vector 31 33 (by omega) = ProductNode0397 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup06Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0397,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail31
theorem ProductGroup06Tail30 : product_segment ProductGroup06Vector 30 34 (by omega) = ProductNode0398 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup06Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0398,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail30
theorem ProductGroup06Tail29 : product_segment ProductGroup06Vector 29 35 (by omega) = ProductNode0399 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup06Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0399,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail29
theorem ProductGroup06Tail28 : product_segment ProductGroup06Vector 28 36 (by omega) = ProductNode0400 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup06Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0400,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail28
theorem ProductGroup06Tail27 : product_segment ProductGroup06Vector 27 37 (by omega) = ProductNode0401 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup06Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0401,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail27
theorem ProductGroup06Tail26 : product_segment ProductGroup06Vector 26 38 (by omega) = ProductNode0402 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup06Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0402,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail26
theorem ProductGroup06Tail25 : product_segment ProductGroup06Vector 25 39 (by omega) = ProductNode0403 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup06Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0403,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail25
theorem ProductGroup06Tail24 : product_segment ProductGroup06Vector 24 40 (by omega) = ProductNode0404 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup06Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0404,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail24
theorem ProductGroup06Tail23 : product_segment ProductGroup06Vector 23 41 (by omega) = ProductNode0405 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup06Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0405,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail23
theorem ProductGroup06Tail22 : product_segment ProductGroup06Vector 22 42 (by omega) = ProductNode0406 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup06Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0406,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail22
theorem ProductGroup06Tail21 : product_segment ProductGroup06Vector 21 43 (by omega) = ProductNode0407 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup06Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0407,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail21
theorem ProductGroup06Tail20 : product_segment ProductGroup06Vector 20 44 (by omega) = ProductNode0408 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup06Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0408,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail20
theorem ProductGroup06Tail19 : product_segment ProductGroup06Vector 19 45 (by omega) = ProductNode0409 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup06Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0409,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail19
theorem ProductGroup06Tail18 : product_segment ProductGroup06Vector 18 46 (by omega) = ProductNode0410 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup06Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0410,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail18
theorem ProductGroup06Tail17 : product_segment ProductGroup06Vector 17 47 (by omega) = ProductNode0411 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup06Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0411,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail17
theorem ProductGroup06Tail16 : product_segment ProductGroup06Vector 16 48 (by omega) = ProductNode0412 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup06Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0412,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail16
theorem ProductGroup06Tail15 : product_segment ProductGroup06Vector 15 49 (by omega) = ProductNode0413 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup06Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0413,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail15
theorem ProductGroup06Tail14 : product_segment ProductGroup06Vector 14 50 (by omega) = ProductNode0414 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup06Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0414,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail14
theorem ProductGroup06Tail13 : product_segment ProductGroup06Vector 13 51 (by omega) = ProductNode0415 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup06Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0415,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail13
theorem ProductGroup06Tail12 : product_segment ProductGroup06Vector 12 52 (by omega) = ProductNode0416 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup06Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0416,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail12
theorem ProductGroup06Tail11 : product_segment ProductGroup06Vector 11 53 (by omega) = ProductNode0417 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup06Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0417,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail11
theorem ProductGroup06Tail10 : product_segment ProductGroup06Vector 10 54 (by omega) = ProductNode0418 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup06Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0418,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail10
theorem ProductGroup06Tail09 : product_segment ProductGroup06Vector 9 55 (by omega) = ProductNode0419 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup06Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0419,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail09
theorem ProductGroup06Tail08 : product_segment ProductGroup06Vector 8 56 (by omega) = ProductNode0420 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup06Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0420,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail08
theorem ProductGroup06Tail07 : product_segment ProductGroup06Vector 7 57 (by omega) = ProductNode0421 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup06Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0421,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail07
theorem ProductGroup06Tail06 : product_segment ProductGroup06Vector 6 58 (by omega) = ProductNode0422 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup06Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0422,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail06
theorem ProductGroup06Tail05 : product_segment ProductGroup06Vector 5 59 (by omega) = ProductNode0423 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup06Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0423,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail05
theorem ProductGroup06Tail04 : product_segment ProductGroup06Vector 4 60 (by omega) = ProductNode0424 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup06Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0424,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail04
theorem ProductGroup06Tail03 : product_segment ProductGroup06Vector 3 61 (by omega) = ProductNode0425 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup06Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0425,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail03
theorem ProductGroup06Tail02 : product_segment ProductGroup06Vector 2 62 (by omega) = ProductNode0426 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup06Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0426,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail02
theorem ProductGroup06Tail01 : product_segment ProductGroup06Vector 1 63 (by omega) = ProductNode0427 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup06Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0427,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail01
theorem ProductGroup06Tail00 : product_segment ProductGroup06Vector 0 64 (by omega) = ProductNode0428 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup06Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup06Vector,ProductEqs,ProductNode0428,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup06Tail00
end AspisRefine.PinnedArithmetic
