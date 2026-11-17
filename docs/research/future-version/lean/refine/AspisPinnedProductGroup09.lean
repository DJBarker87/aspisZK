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
def ProductGroup09Vector (j : Fin 64) : WideExact := if group j = ⟨9,by omega⟩ then ProductEqs j else 0
theorem ProductGroup09Tail64 : product_segment ProductGroup09Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup09Tail64
theorem ProductGroup09Tail63 : product_segment ProductGroup09Vector 63 1 (by omega) = ProductNode0132 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup09Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0132,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail63
theorem ProductGroup09Tail62 : product_segment ProductGroup09Vector 62 2 (by omega) = ProductNode0133 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup09Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0133,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail62
theorem ProductGroup09Tail61 : product_segment ProductGroup09Vector 61 3 (by omega) = ProductNode0134 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup09Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0134,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail61
theorem ProductGroup09Tail60 : product_segment ProductGroup09Vector 60 4 (by omega) = ProductNode0135 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup09Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0135,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail60
theorem ProductGroup09Tail59 : product_segment ProductGroup09Vector 59 5 (by omega) = ProductNode0136 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup09Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0136,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail59
theorem ProductGroup09Tail58 : product_segment ProductGroup09Vector 58 6 (by omega) = ProductNode0137 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup09Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0137,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail58
theorem ProductGroup09Tail57 : product_segment ProductGroup09Vector 57 7 (by omega) = ProductNode0138 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup09Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0138,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail57
theorem ProductGroup09Tail56 : product_segment ProductGroup09Vector 56 8 (by omega) = ProductNode0139 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup09Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0139,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail56
theorem ProductGroup09Tail55 : product_segment ProductGroup09Vector 55 9 (by omega) = ProductNode0140 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup09Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0140,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail55
theorem ProductGroup09Tail54 : product_segment ProductGroup09Vector 54 10 (by omega) = ProductNode0141 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup09Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0141,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail54
theorem ProductGroup09Tail53 : product_segment ProductGroup09Vector 53 11 (by omega) = ProductNode0142 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup09Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0142,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail53
theorem ProductGroup09Tail52 : product_segment ProductGroup09Vector 52 12 (by omega) = ProductNode0143 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup09Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0143,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail52
theorem ProductGroup09Tail51 : product_segment ProductGroup09Vector 51 13 (by omega) = ProductNode0144 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup09Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0144,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail51
theorem ProductGroup09Tail50 : product_segment ProductGroup09Vector 50 14 (by omega) = ProductNode0145 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup09Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0145,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail50
theorem ProductGroup09Tail49 : product_segment ProductGroup09Vector 49 15 (by omega) = ProductNode0146 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup09Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0146,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail49
theorem ProductGroup09Tail48 : product_segment ProductGroup09Vector 48 16 (by omega) = ProductNode0147 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup09Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0147,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail48
theorem ProductGroup09Tail47 : product_segment ProductGroup09Vector 47 17 (by omega) = ProductNode0148 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup09Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0148,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail47
theorem ProductGroup09Tail46 : product_segment ProductGroup09Vector 46 18 (by omega) = ProductNode0149 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup09Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0149,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail46
theorem ProductGroup09Tail45 : product_segment ProductGroup09Vector 45 19 (by omega) = ProductNode0541 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup09Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0541,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail45
theorem ProductGroup09Tail44 : product_segment ProductGroup09Vector 44 20 (by omega) = ProductNode0542 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup09Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0542,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail44
theorem ProductGroup09Tail43 : product_segment ProductGroup09Vector 43 21 (by omega) = ProductNode0543 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup09Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0543,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail43
theorem ProductGroup09Tail42 : product_segment ProductGroup09Vector 42 22 (by omega) = ProductNode0544 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup09Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0544,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail42
theorem ProductGroup09Tail41 : product_segment ProductGroup09Vector 41 23 (by omega) = ProductNode0545 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup09Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0545,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail41
theorem ProductGroup09Tail40 : product_segment ProductGroup09Vector 40 24 (by omega) = ProductNode0546 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup09Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0546,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail40
theorem ProductGroup09Tail39 : product_segment ProductGroup09Vector 39 25 (by omega) = ProductNode0547 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup09Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0547,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail39
theorem ProductGroup09Tail38 : product_segment ProductGroup09Vector 38 26 (by omega) = ProductNode0548 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup09Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0548,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail38
theorem ProductGroup09Tail37 : product_segment ProductGroup09Vector 37 27 (by omega) = ProductNode0549 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup09Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0549,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail37
theorem ProductGroup09Tail36 : product_segment ProductGroup09Vector 36 28 (by omega) = ProductNode0550 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup09Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0550,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail36
theorem ProductGroup09Tail35 : product_segment ProductGroup09Vector 35 29 (by omega) = ProductNode0551 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup09Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0551,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail35
theorem ProductGroup09Tail34 : product_segment ProductGroup09Vector 34 30 (by omega) = ProductNode0552 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup09Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0552,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail34
theorem ProductGroup09Tail33 : product_segment ProductGroup09Vector 33 31 (by omega) = ProductNode0553 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup09Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0553,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail33
theorem ProductGroup09Tail32 : product_segment ProductGroup09Vector 32 32 (by omega) = ProductNode0554 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup09Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0554,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail32
theorem ProductGroup09Tail31 : product_segment ProductGroup09Vector 31 33 (by omega) = ProductNode0555 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup09Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0555,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail31
theorem ProductGroup09Tail30 : product_segment ProductGroup09Vector 30 34 (by omega) = ProductNode0556 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup09Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0556,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail30
theorem ProductGroup09Tail29 : product_segment ProductGroup09Vector 29 35 (by omega) = ProductNode0557 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup09Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0557,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail29
theorem ProductGroup09Tail28 : product_segment ProductGroup09Vector 28 36 (by omega) = ProductNode0558 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup09Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0558,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail28
theorem ProductGroup09Tail27 : product_segment ProductGroup09Vector 27 37 (by omega) = ProductNode0559 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup09Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0559,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail27
theorem ProductGroup09Tail26 : product_segment ProductGroup09Vector 26 38 (by omega) = ProductNode0560 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup09Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0560,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail26
theorem ProductGroup09Tail25 : product_segment ProductGroup09Vector 25 39 (by omega) = ProductNode0561 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup09Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0561,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail25
theorem ProductGroup09Tail24 : product_segment ProductGroup09Vector 24 40 (by omega) = ProductNode0562 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup09Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0562,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail24
theorem ProductGroup09Tail23 : product_segment ProductGroup09Vector 23 41 (by omega) = ProductNode0563 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup09Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0563,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail23
theorem ProductGroup09Tail22 : product_segment ProductGroup09Vector 22 42 (by omega) = ProductNode0564 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup09Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0564,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail22
theorem ProductGroup09Tail21 : product_segment ProductGroup09Vector 21 43 (by omega) = ProductNode0565 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup09Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0565,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail21
theorem ProductGroup09Tail20 : product_segment ProductGroup09Vector 20 44 (by omega) = ProductNode0566 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup09Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0566,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail20
theorem ProductGroup09Tail19 : product_segment ProductGroup09Vector 19 45 (by omega) = ProductNode0567 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup09Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0567,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail19
theorem ProductGroup09Tail18 : product_segment ProductGroup09Vector 18 46 (by omega) = ProductNode0568 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup09Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0568,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail18
theorem ProductGroup09Tail17 : product_segment ProductGroup09Vector 17 47 (by omega) = ProductNode0569 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup09Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0569,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail17
theorem ProductGroup09Tail16 : product_segment ProductGroup09Vector 16 48 (by omega) = ProductNode0570 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup09Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0570,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail16
theorem ProductGroup09Tail15 : product_segment ProductGroup09Vector 15 49 (by omega) = ProductNode0571 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup09Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0571,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail15
theorem ProductGroup09Tail14 : product_segment ProductGroup09Vector 14 50 (by omega) = ProductNode0572 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup09Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0572,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail14
theorem ProductGroup09Tail13 : product_segment ProductGroup09Vector 13 51 (by omega) = ProductNode0573 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup09Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0573,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail13
theorem ProductGroup09Tail12 : product_segment ProductGroup09Vector 12 52 (by omega) = ProductNode0574 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup09Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0574,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail12
theorem ProductGroup09Tail11 : product_segment ProductGroup09Vector 11 53 (by omega) = ProductNode0575 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup09Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0575,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail11
theorem ProductGroup09Tail10 : product_segment ProductGroup09Vector 10 54 (by omega) = ProductNode0576 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup09Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0576,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail10
theorem ProductGroup09Tail09 : product_segment ProductGroup09Vector 9 55 (by omega) = ProductNode0577 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup09Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0577,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail09
theorem ProductGroup09Tail08 : product_segment ProductGroup09Vector 8 56 (by omega) = ProductNode0578 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup09Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0578,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail08
theorem ProductGroup09Tail07 : product_segment ProductGroup09Vector 7 57 (by omega) = ProductNode0579 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup09Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0579,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail07
theorem ProductGroup09Tail06 : product_segment ProductGroup09Vector 6 58 (by omega) = ProductNode0580 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup09Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0580,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail06
theorem ProductGroup09Tail05 : product_segment ProductGroup09Vector 5 59 (by omega) = ProductNode0581 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup09Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0581,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail05
theorem ProductGroup09Tail04 : product_segment ProductGroup09Vector 4 60 (by omega) = ProductNode0582 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup09Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0582,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail04
theorem ProductGroup09Tail03 : product_segment ProductGroup09Vector 3 61 (by omega) = ProductNode0583 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup09Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0583,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail03
theorem ProductGroup09Tail02 : product_segment ProductGroup09Vector 2 62 (by omega) = ProductNode0584 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup09Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0584,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail02
theorem ProductGroup09Tail01 : product_segment ProductGroup09Vector 1 63 (by omega) = ProductNode0585 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup09Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0585,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail01
theorem ProductGroup09Tail00 : product_segment ProductGroup09Vector 0 64 (by omega) = ProductNode0586 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup09Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup09Vector,ProductEqs,ProductNode0586,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup09Tail00
end AspisRefine.PinnedArithmetic
