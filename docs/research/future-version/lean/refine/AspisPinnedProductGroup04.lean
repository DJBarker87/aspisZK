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
def ProductGroup04Vector (j : Fin 64) : WideExact := if group j = ⟨4,by omega⟩ then ProductEqs j else 0
theorem ProductGroup04Tail64 : product_segment ProductGroup04Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup04Tail64
theorem ProductGroup04Tail63 : product_segment ProductGroup04Vector 63 1 (by omega) = ProductNode0132 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup04Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0132,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail63
theorem ProductGroup04Tail62 : product_segment ProductGroup04Vector 62 2 (by omega) = ProductNode0133 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup04Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0133,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail62
theorem ProductGroup04Tail61 : product_segment ProductGroup04Vector 61 3 (by omega) = ProductNode0134 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup04Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0134,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail61
theorem ProductGroup04Tail60 : product_segment ProductGroup04Vector 60 4 (by omega) = ProductNode0135 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup04Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0135,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail60
theorem ProductGroup04Tail59 : product_segment ProductGroup04Vector 59 5 (by omega) = ProductNode0136 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup04Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0136,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail59
theorem ProductGroup04Tail58 : product_segment ProductGroup04Vector 58 6 (by omega) = ProductNode0137 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup04Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0137,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail58
theorem ProductGroup04Tail57 : product_segment ProductGroup04Vector 57 7 (by omega) = ProductNode0138 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup04Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0138,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail57
theorem ProductGroup04Tail56 : product_segment ProductGroup04Vector 56 8 (by omega) = ProductNode0253 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup04Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0253,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail56
theorem ProductGroup04Tail55 : product_segment ProductGroup04Vector 55 9 (by omega) = ProductNode0254 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup04Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0254,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail55
theorem ProductGroup04Tail54 : product_segment ProductGroup04Vector 54 10 (by omega) = ProductNode0255 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup04Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0255,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail54
theorem ProductGroup04Tail53 : product_segment ProductGroup04Vector 53 11 (by omega) = ProductNode0256 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup04Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0256,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail53
theorem ProductGroup04Tail52 : product_segment ProductGroup04Vector 52 12 (by omega) = ProductNode0257 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup04Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0257,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail52
theorem ProductGroup04Tail51 : product_segment ProductGroup04Vector 51 13 (by omega) = ProductNode0258 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup04Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0258,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail51
theorem ProductGroup04Tail50 : product_segment ProductGroup04Vector 50 14 (by omega) = ProductNode0259 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup04Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0259,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail50
theorem ProductGroup04Tail49 : product_segment ProductGroup04Vector 49 15 (by omega) = ProductNode0260 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup04Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0260,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail49
theorem ProductGroup04Tail48 : product_segment ProductGroup04Vector 48 16 (by omega) = ProductNode0261 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup04Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0261,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail48
theorem ProductGroup04Tail47 : product_segment ProductGroup04Vector 47 17 (by omega) = ProductNode0262 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup04Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0262,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail47
theorem ProductGroup04Tail46 : product_segment ProductGroup04Vector 46 18 (by omega) = ProductNode0263 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup04Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0263,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail46
theorem ProductGroup04Tail45 : product_segment ProductGroup04Vector 45 19 (by omega) = ProductNode0264 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup04Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0264,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail45
theorem ProductGroup04Tail44 : product_segment ProductGroup04Vector 44 20 (by omega) = ProductNode0265 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup04Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0265,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail44
theorem ProductGroup04Tail43 : product_segment ProductGroup04Vector 43 21 (by omega) = ProductNode0266 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup04Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0266,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail43
theorem ProductGroup04Tail42 : product_segment ProductGroup04Vector 42 22 (by omega) = ProductNode0267 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup04Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0267,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail42
theorem ProductGroup04Tail41 : product_segment ProductGroup04Vector 41 23 (by omega) = ProductNode0268 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup04Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0268,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail41
theorem ProductGroup04Tail40 : product_segment ProductGroup04Vector 40 24 (by omega) = ProductNode0269 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup04Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0269,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail40
theorem ProductGroup04Tail39 : product_segment ProductGroup04Vector 39 25 (by omega) = ProductNode0270 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup04Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0270,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail39
theorem ProductGroup04Tail38 : product_segment ProductGroup04Vector 38 26 (by omega) = ProductNode0271 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup04Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0271,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail38
theorem ProductGroup04Tail37 : product_segment ProductGroup04Vector 37 27 (by omega) = ProductNode0272 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup04Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0272,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail37
theorem ProductGroup04Tail36 : product_segment ProductGroup04Vector 36 28 (by omega) = ProductNode0273 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup04Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0273,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail36
theorem ProductGroup04Tail35 : product_segment ProductGroup04Vector 35 29 (by omega) = ProductNode0274 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup04Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0274,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail35
theorem ProductGroup04Tail34 : product_segment ProductGroup04Vector 34 30 (by omega) = ProductNode0275 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup04Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0275,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail34
theorem ProductGroup04Tail33 : product_segment ProductGroup04Vector 33 31 (by omega) = ProductNode0276 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup04Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0276,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail33
theorem ProductGroup04Tail32 : product_segment ProductGroup04Vector 32 32 (by omega) = ProductNode0277 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup04Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0277,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail32
theorem ProductGroup04Tail31 : product_segment ProductGroup04Vector 31 33 (by omega) = ProductNode0278 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup04Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0278,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail31
theorem ProductGroup04Tail30 : product_segment ProductGroup04Vector 30 34 (by omega) = ProductNode0279 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup04Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0279,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail30
theorem ProductGroup04Tail29 : product_segment ProductGroup04Vector 29 35 (by omega) = ProductNode0280 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup04Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0280,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail29
theorem ProductGroup04Tail28 : product_segment ProductGroup04Vector 28 36 (by omega) = ProductNode0281 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup04Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0281,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail28
theorem ProductGroup04Tail27 : product_segment ProductGroup04Vector 27 37 (by omega) = ProductNode0282 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup04Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0282,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail27
theorem ProductGroup04Tail26 : product_segment ProductGroup04Vector 26 38 (by omega) = ProductNode0283 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup04Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0283,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail26
theorem ProductGroup04Tail25 : product_segment ProductGroup04Vector 25 39 (by omega) = ProductNode0284 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup04Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0284,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail25
theorem ProductGroup04Tail24 : product_segment ProductGroup04Vector 24 40 (by omega) = ProductNode0285 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup04Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0285,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail24
theorem ProductGroup04Tail23 : product_segment ProductGroup04Vector 23 41 (by omega) = ProductNode0286 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup04Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0286,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail23
theorem ProductGroup04Tail22 : product_segment ProductGroup04Vector 22 42 (by omega) = ProductNode0287 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup04Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0287,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail22
theorem ProductGroup04Tail21 : product_segment ProductGroup04Vector 21 43 (by omega) = ProductNode0288 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup04Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0288,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail21
theorem ProductGroup04Tail20 : product_segment ProductGroup04Vector 20 44 (by omega) = ProductNode0289 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup04Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0289,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail20
theorem ProductGroup04Tail19 : product_segment ProductGroup04Vector 19 45 (by omega) = ProductNode0290 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup04Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0290,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail19
theorem ProductGroup04Tail18 : product_segment ProductGroup04Vector 18 46 (by omega) = ProductNode0291 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup04Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0291,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail18
theorem ProductGroup04Tail17 : product_segment ProductGroup04Vector 17 47 (by omega) = ProductNode0292 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup04Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0292,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail17
theorem ProductGroup04Tail16 : product_segment ProductGroup04Vector 16 48 (by omega) = ProductNode0293 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup04Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0293,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail16
theorem ProductGroup04Tail15 : product_segment ProductGroup04Vector 15 49 (by omega) = ProductNode0294 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup04Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0294,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail15
theorem ProductGroup04Tail14 : product_segment ProductGroup04Vector 14 50 (by omega) = ProductNode0295 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup04Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0295,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail14
theorem ProductGroup04Tail13 : product_segment ProductGroup04Vector 13 51 (by omega) = ProductNode0296 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup04Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0296,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail13
theorem ProductGroup04Tail12 : product_segment ProductGroup04Vector 12 52 (by omega) = ProductNode0297 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup04Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0297,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail12
theorem ProductGroup04Tail11 : product_segment ProductGroup04Vector 11 53 (by omega) = ProductNode0298 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup04Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0298,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail11
theorem ProductGroup04Tail10 : product_segment ProductGroup04Vector 10 54 (by omega) = ProductNode0299 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup04Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0299,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail10
theorem ProductGroup04Tail09 : product_segment ProductGroup04Vector 9 55 (by omega) = ProductNode0300 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup04Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0300,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail09
theorem ProductGroup04Tail08 : product_segment ProductGroup04Vector 8 56 (by omega) = ProductNode0301 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup04Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0301,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail08
theorem ProductGroup04Tail07 : product_segment ProductGroup04Vector 7 57 (by omega) = ProductNode0302 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup04Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0302,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail07
theorem ProductGroup04Tail06 : product_segment ProductGroup04Vector 6 58 (by omega) = ProductNode0303 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup04Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0303,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail06
theorem ProductGroup04Tail05 : product_segment ProductGroup04Vector 5 59 (by omega) = ProductNode0304 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup04Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0304,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail05
theorem ProductGroup04Tail04 : product_segment ProductGroup04Vector 4 60 (by omega) = ProductNode0305 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup04Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0305,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail04
theorem ProductGroup04Tail03 : product_segment ProductGroup04Vector 3 61 (by omega) = ProductNode0306 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup04Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0306,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail03
theorem ProductGroup04Tail02 : product_segment ProductGroup04Vector 2 62 (by omega) = ProductNode0307 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup04Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0307,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail02
theorem ProductGroup04Tail01 : product_segment ProductGroup04Vector 1 63 (by omega) = ProductNode0308 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup04Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0308,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail01
theorem ProductGroup04Tail00 : product_segment ProductGroup04Vector 0 64 (by omega) = ProductNode0309 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup04Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup04Vector,ProductEqs,ProductNode0309,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup04Tail00
end AspisRefine.PinnedArithmetic
