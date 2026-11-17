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
def ProductGroup08Vector (j : Fin 64) : WideExact := if group j = ⟨8,by omega⟩ then ProductEqs j else 0
theorem ProductGroup08Tail64 : product_segment ProductGroup08Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup08Tail64
theorem ProductGroup08Tail63 : product_segment ProductGroup08Vector 63 1 (by omega) = ProductNode0132 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup08Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0132,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail63
theorem ProductGroup08Tail62 : product_segment ProductGroup08Vector 62 2 (by omega) = ProductNode0133 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup08Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0133,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail62
theorem ProductGroup08Tail61 : product_segment ProductGroup08Vector 61 3 (by omega) = ProductNode0134 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup08Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0134,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail61
theorem ProductGroup08Tail60 : product_segment ProductGroup08Vector 60 4 (by omega) = ProductNode0135 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup08Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0135,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail60
theorem ProductGroup08Tail59 : product_segment ProductGroup08Vector 59 5 (by omega) = ProductNode0136 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup08Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0136,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail59
theorem ProductGroup08Tail58 : product_segment ProductGroup08Vector 58 6 (by omega) = ProductNode0137 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup08Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0137,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail58
theorem ProductGroup08Tail57 : product_segment ProductGroup08Vector 57 7 (by omega) = ProductNode0138 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup08Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0138,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail57
theorem ProductGroup08Tail56 : product_segment ProductGroup08Vector 56 8 (by omega) = ProductNode0139 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup08Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0139,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail56
theorem ProductGroup08Tail55 : product_segment ProductGroup08Vector 55 9 (by omega) = ProductNode0140 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup08Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0140,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail55
theorem ProductGroup08Tail54 : product_segment ProductGroup08Vector 54 10 (by omega) = ProductNode0141 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup08Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0141,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail54
theorem ProductGroup08Tail53 : product_segment ProductGroup08Vector 53 11 (by omega) = ProductNode0142 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup08Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0142,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail53
theorem ProductGroup08Tail52 : product_segment ProductGroup08Vector 52 12 (by omega) = ProductNode0143 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup08Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0143,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail52
theorem ProductGroup08Tail51 : product_segment ProductGroup08Vector 51 13 (by omega) = ProductNode0144 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup08Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0144,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail51
theorem ProductGroup08Tail50 : product_segment ProductGroup08Vector 50 14 (by omega) = ProductNode0145 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup08Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0145,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail50
theorem ProductGroup08Tail49 : product_segment ProductGroup08Vector 49 15 (by omega) = ProductNode0146 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup08Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0146,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail49
theorem ProductGroup08Tail48 : product_segment ProductGroup08Vector 48 16 (by omega) = ProductNode0147 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup08Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0147,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail48
theorem ProductGroup08Tail47 : product_segment ProductGroup08Vector 47 17 (by omega) = ProductNode0493 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup08Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0493,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail47
theorem ProductGroup08Tail46 : product_segment ProductGroup08Vector 46 18 (by omega) = ProductNode0494 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup08Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0494,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail46
theorem ProductGroup08Tail45 : product_segment ProductGroup08Vector 45 19 (by omega) = ProductNode0495 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup08Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0495,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail45
theorem ProductGroup08Tail44 : product_segment ProductGroup08Vector 44 20 (by omega) = ProductNode0496 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup08Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0496,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail44
theorem ProductGroup08Tail43 : product_segment ProductGroup08Vector 43 21 (by omega) = ProductNode0497 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup08Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0497,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail43
theorem ProductGroup08Tail42 : product_segment ProductGroup08Vector 42 22 (by omega) = ProductNode0498 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup08Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0498,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail42
theorem ProductGroup08Tail41 : product_segment ProductGroup08Vector 41 23 (by omega) = ProductNode0499 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup08Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0499,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail41
theorem ProductGroup08Tail40 : product_segment ProductGroup08Vector 40 24 (by omega) = ProductNode0500 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup08Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0500,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail40
theorem ProductGroup08Tail39 : product_segment ProductGroup08Vector 39 25 (by omega) = ProductNode0501 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup08Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0501,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail39
theorem ProductGroup08Tail38 : product_segment ProductGroup08Vector 38 26 (by omega) = ProductNode0502 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup08Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0502,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail38
theorem ProductGroup08Tail37 : product_segment ProductGroup08Vector 37 27 (by omega) = ProductNode0503 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup08Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0503,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail37
theorem ProductGroup08Tail36 : product_segment ProductGroup08Vector 36 28 (by omega) = ProductNode0504 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup08Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0504,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail36
theorem ProductGroup08Tail35 : product_segment ProductGroup08Vector 35 29 (by omega) = ProductNode0505 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup08Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0505,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail35
theorem ProductGroup08Tail34 : product_segment ProductGroup08Vector 34 30 (by omega) = ProductNode0506 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup08Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0506,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail34
theorem ProductGroup08Tail33 : product_segment ProductGroup08Vector 33 31 (by omega) = ProductNode0507 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup08Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0507,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail33
theorem ProductGroup08Tail32 : product_segment ProductGroup08Vector 32 32 (by omega) = ProductNode0508 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup08Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0508,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail32
theorem ProductGroup08Tail31 : product_segment ProductGroup08Vector 31 33 (by omega) = ProductNode0509 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup08Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0509,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail31
theorem ProductGroup08Tail30 : product_segment ProductGroup08Vector 30 34 (by omega) = ProductNode0510 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup08Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0510,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail30
theorem ProductGroup08Tail29 : product_segment ProductGroup08Vector 29 35 (by omega) = ProductNode0511 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup08Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0511,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail29
theorem ProductGroup08Tail28 : product_segment ProductGroup08Vector 28 36 (by omega) = ProductNode0512 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup08Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0512,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail28
theorem ProductGroup08Tail27 : product_segment ProductGroup08Vector 27 37 (by omega) = ProductNode0513 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup08Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0513,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail27
theorem ProductGroup08Tail26 : product_segment ProductGroup08Vector 26 38 (by omega) = ProductNode0514 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup08Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0514,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail26
theorem ProductGroup08Tail25 : product_segment ProductGroup08Vector 25 39 (by omega) = ProductNode0515 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup08Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0515,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail25
theorem ProductGroup08Tail24 : product_segment ProductGroup08Vector 24 40 (by omega) = ProductNode0516 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup08Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0516,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail24
theorem ProductGroup08Tail23 : product_segment ProductGroup08Vector 23 41 (by omega) = ProductNode0517 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup08Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0517,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail23
theorem ProductGroup08Tail22 : product_segment ProductGroup08Vector 22 42 (by omega) = ProductNode0518 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup08Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0518,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail22
theorem ProductGroup08Tail21 : product_segment ProductGroup08Vector 21 43 (by omega) = ProductNode0519 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup08Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0519,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail21
theorem ProductGroup08Tail20 : product_segment ProductGroup08Vector 20 44 (by omega) = ProductNode0520 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup08Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0520,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail20
theorem ProductGroup08Tail19 : product_segment ProductGroup08Vector 19 45 (by omega) = ProductNode0521 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup08Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0521,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail19
theorem ProductGroup08Tail18 : product_segment ProductGroup08Vector 18 46 (by omega) = ProductNode0522 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup08Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0522,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail18
theorem ProductGroup08Tail17 : product_segment ProductGroup08Vector 17 47 (by omega) = ProductNode0523 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup08Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0523,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail17
theorem ProductGroup08Tail16 : product_segment ProductGroup08Vector 16 48 (by omega) = ProductNode0524 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup08Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0524,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail16
theorem ProductGroup08Tail15 : product_segment ProductGroup08Vector 15 49 (by omega) = ProductNode0525 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup08Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0525,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail15
theorem ProductGroup08Tail14 : product_segment ProductGroup08Vector 14 50 (by omega) = ProductNode0526 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup08Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0526,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail14
theorem ProductGroup08Tail13 : product_segment ProductGroup08Vector 13 51 (by omega) = ProductNode0527 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup08Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0527,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail13
theorem ProductGroup08Tail12 : product_segment ProductGroup08Vector 12 52 (by omega) = ProductNode0528 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup08Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0528,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail12
theorem ProductGroup08Tail11 : product_segment ProductGroup08Vector 11 53 (by omega) = ProductNode0529 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup08Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0529,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail11
theorem ProductGroup08Tail10 : product_segment ProductGroup08Vector 10 54 (by omega) = ProductNode0530 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup08Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0530,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail10
theorem ProductGroup08Tail09 : product_segment ProductGroup08Vector 9 55 (by omega) = ProductNode0531 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup08Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0531,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail09
theorem ProductGroup08Tail08 : product_segment ProductGroup08Vector 8 56 (by omega) = ProductNode0532 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup08Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0532,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail08
theorem ProductGroup08Tail07 : product_segment ProductGroup08Vector 7 57 (by omega) = ProductNode0533 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup08Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0533,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail07
theorem ProductGroup08Tail06 : product_segment ProductGroup08Vector 6 58 (by omega) = ProductNode0534 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup08Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0534,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail06
theorem ProductGroup08Tail05 : product_segment ProductGroup08Vector 5 59 (by omega) = ProductNode0535 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup08Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0535,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail05
theorem ProductGroup08Tail04 : product_segment ProductGroup08Vector 4 60 (by omega) = ProductNode0536 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup08Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0536,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail04
theorem ProductGroup08Tail03 : product_segment ProductGroup08Vector 3 61 (by omega) = ProductNode0537 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup08Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0537,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail03
theorem ProductGroup08Tail02 : product_segment ProductGroup08Vector 2 62 (by omega) = ProductNode0538 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup08Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0538,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail02
theorem ProductGroup08Tail01 : product_segment ProductGroup08Vector 1 63 (by omega) = ProductNode0539 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup08Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0539,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail01
theorem ProductGroup08Tail00 : product_segment ProductGroup08Vector 0 64 (by omega) = ProductNode0540 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup08Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup08Vector,ProductEqs,ProductNode0540,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup08Tail00
end AspisRefine.PinnedArithmetic
