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
def ProductGroup02Vector (j : Fin 64) : WideExact := if group j = ⟨2,by omega⟩ then ProductEqs j else 0
theorem ProductGroup02Tail64 : product_segment ProductGroup02Vector 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by
  rw [product_segment_empty,product_word_zero]
#print axioms ProductGroup02Tail64
theorem ProductGroup02Tail63 : product_segment ProductGroup02Vector 63 1 (by omega) = ProductNode0132 := by
  rw [product_segment_step _ 63 0 (by omega),ProductGroup02Tail64]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0132,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail63
theorem ProductGroup02Tail62 : product_segment ProductGroup02Vector 62 2 (by omega) = ProductNode0133 := by
  rw [product_segment_step _ 62 1 (by omega),ProductGroup02Tail63]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0133,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail62
theorem ProductGroup02Tail61 : product_segment ProductGroup02Vector 61 3 (by omega) = ProductNode0134 := by
  rw [product_segment_step _ 61 2 (by omega),ProductGroup02Tail62]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0134,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail61
theorem ProductGroup02Tail60 : product_segment ProductGroup02Vector 60 4 (by omega) = ProductNode0135 := by
  rw [product_segment_step _ 60 3 (by omega),ProductGroup02Tail61]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0135,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail60
theorem ProductGroup02Tail59 : product_segment ProductGroup02Vector 59 5 (by omega) = ProductNode0136 := by
  rw [product_segment_step _ 59 4 (by omega),ProductGroup02Tail60]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0136,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail59
theorem ProductGroup02Tail58 : product_segment ProductGroup02Vector 58 6 (by omega) = ProductNode0137 := by
  rw [product_segment_step _ 58 5 (by omega),ProductGroup02Tail59]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0137,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail58
theorem ProductGroup02Tail57 : product_segment ProductGroup02Vector 57 7 (by omega) = ProductNode0138 := by
  rw [product_segment_step _ 57 6 (by omega),ProductGroup02Tail58]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0138,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail57
theorem ProductGroup02Tail56 : product_segment ProductGroup02Vector 56 8 (by omega) = ProductNode0139 := by
  rw [product_segment_step _ 56 7 (by omega),ProductGroup02Tail57]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0139,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail56
theorem ProductGroup02Tail55 : product_segment ProductGroup02Vector 55 9 (by omega) = ProductNode0140 := by
  rw [product_segment_step _ 55 8 (by omega),ProductGroup02Tail56]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0140,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail55
theorem ProductGroup02Tail54 : product_segment ProductGroup02Vector 54 10 (by omega) = ProductNode0141 := by
  rw [product_segment_step _ 54 9 (by omega),ProductGroup02Tail55]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0141,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail54
theorem ProductGroup02Tail53 : product_segment ProductGroup02Vector 53 11 (by omega) = ProductNode0142 := by
  rw [product_segment_step _ 53 10 (by omega),ProductGroup02Tail54]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0142,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail53
theorem ProductGroup02Tail52 : product_segment ProductGroup02Vector 52 12 (by omega) = ProductNode0143 := by
  rw [product_segment_step _ 52 11 (by omega),ProductGroup02Tail53]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0143,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail52
theorem ProductGroup02Tail51 : product_segment ProductGroup02Vector 51 13 (by omega) = ProductNode0144 := by
  rw [product_segment_step _ 51 12 (by omega),ProductGroup02Tail52]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0144,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail51
theorem ProductGroup02Tail50 : product_segment ProductGroup02Vector 50 14 (by omega) = ProductNode0198 := by
  rw [product_segment_step _ 50 13 (by omega),ProductGroup02Tail51]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0198,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail50
theorem ProductGroup02Tail49 : product_segment ProductGroup02Vector 49 15 (by omega) = ProductNode0199 := by
  rw [product_segment_step _ 49 14 (by omega),ProductGroup02Tail50]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0199,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail49
theorem ProductGroup02Tail48 : product_segment ProductGroup02Vector 48 16 (by omega) = ProductNode0200 := by
  rw [product_segment_step _ 48 15 (by omega),ProductGroup02Tail49]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0200,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail48
theorem ProductGroup02Tail47 : product_segment ProductGroup02Vector 47 17 (by omega) = ProductNode0201 := by
  rw [product_segment_step _ 47 16 (by omega),ProductGroup02Tail48]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0201,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail47
theorem ProductGroup02Tail46 : product_segment ProductGroup02Vector 46 18 (by omega) = ProductNode0202 := by
  rw [product_segment_step _ 46 17 (by omega),ProductGroup02Tail47]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0202,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail46
theorem ProductGroup02Tail45 : product_segment ProductGroup02Vector 45 19 (by omega) = ProductNode0203 := by
  rw [product_segment_step _ 45 18 (by omega),ProductGroup02Tail46]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0203,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail45
theorem ProductGroup02Tail44 : product_segment ProductGroup02Vector 44 20 (by omega) = ProductNode0204 := by
  rw [product_segment_step _ 44 19 (by omega),ProductGroup02Tail45]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0204,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail44
theorem ProductGroup02Tail43 : product_segment ProductGroup02Vector 43 21 (by omega) = ProductNode0205 := by
  rw [product_segment_step _ 43 20 (by omega),ProductGroup02Tail44]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0205,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail43
theorem ProductGroup02Tail42 : product_segment ProductGroup02Vector 42 22 (by omega) = ProductNode0206 := by
  rw [product_segment_step _ 42 21 (by omega),ProductGroup02Tail43]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0206,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail42
theorem ProductGroup02Tail41 : product_segment ProductGroup02Vector 41 23 (by omega) = ProductNode0207 := by
  rw [product_segment_step _ 41 22 (by omega),ProductGroup02Tail42]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0207,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail41
theorem ProductGroup02Tail40 : product_segment ProductGroup02Vector 40 24 (by omega) = ProductNode0208 := by
  rw [product_segment_step _ 40 23 (by omega),ProductGroup02Tail41]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0208,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail40
theorem ProductGroup02Tail39 : product_segment ProductGroup02Vector 39 25 (by omega) = ProductNode0209 := by
  rw [product_segment_step _ 39 24 (by omega),ProductGroup02Tail40]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0209,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail39
theorem ProductGroup02Tail38 : product_segment ProductGroup02Vector 38 26 (by omega) = ProductNode0210 := by
  rw [product_segment_step _ 38 25 (by omega),ProductGroup02Tail39]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0210,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail38
theorem ProductGroup02Tail37 : product_segment ProductGroup02Vector 37 27 (by omega) = ProductNode0211 := by
  rw [product_segment_step _ 37 26 (by omega),ProductGroup02Tail38]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0211,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail37
theorem ProductGroup02Tail36 : product_segment ProductGroup02Vector 36 28 (by omega) = ProductNode0212 := by
  rw [product_segment_step _ 36 27 (by omega),ProductGroup02Tail37]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0212,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail36
theorem ProductGroup02Tail35 : product_segment ProductGroup02Vector 35 29 (by omega) = ProductNode0213 := by
  rw [product_segment_step _ 35 28 (by omega),ProductGroup02Tail36]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0213,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail35
theorem ProductGroup02Tail34 : product_segment ProductGroup02Vector 34 30 (by omega) = ProductNode0214 := by
  rw [product_segment_step _ 34 29 (by omega),ProductGroup02Tail35]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0214,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail34
theorem ProductGroup02Tail33 : product_segment ProductGroup02Vector 33 31 (by omega) = ProductNode0215 := by
  rw [product_segment_step _ 33 30 (by omega),ProductGroup02Tail34]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0215,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail33
theorem ProductGroup02Tail32 : product_segment ProductGroup02Vector 32 32 (by omega) = ProductNode0216 := by
  rw [product_segment_step _ 32 31 (by omega),ProductGroup02Tail33]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0216,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail32
theorem ProductGroup02Tail31 : product_segment ProductGroup02Vector 31 33 (by omega) = ProductNode0217 := by
  rw [product_segment_step _ 31 32 (by omega),ProductGroup02Tail32]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0217,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail31
theorem ProductGroup02Tail30 : product_segment ProductGroup02Vector 30 34 (by omega) = ProductNode0218 := by
  rw [product_segment_step _ 30 33 (by omega),ProductGroup02Tail31]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0218,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail30
theorem ProductGroup02Tail29 : product_segment ProductGroup02Vector 29 35 (by omega) = ProductNode0219 := by
  rw [product_segment_step _ 29 34 (by omega),ProductGroup02Tail30]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0219,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail29
theorem ProductGroup02Tail28 : product_segment ProductGroup02Vector 28 36 (by omega) = ProductNode0220 := by
  rw [product_segment_step _ 28 35 (by omega),ProductGroup02Tail29]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0220,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail28
theorem ProductGroup02Tail27 : product_segment ProductGroup02Vector 27 37 (by omega) = ProductNode0221 := by
  rw [product_segment_step _ 27 36 (by omega),ProductGroup02Tail28]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0221,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail27
theorem ProductGroup02Tail26 : product_segment ProductGroup02Vector 26 38 (by omega) = ProductNode0222 := by
  rw [product_segment_step _ 26 37 (by omega),ProductGroup02Tail27]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0222,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail26
theorem ProductGroup02Tail25 : product_segment ProductGroup02Vector 25 39 (by omega) = ProductNode0223 := by
  rw [product_segment_step _ 25 38 (by omega),ProductGroup02Tail26]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0223,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail25
theorem ProductGroup02Tail24 : product_segment ProductGroup02Vector 24 40 (by omega) = ProductNode0224 := by
  rw [product_segment_step _ 24 39 (by omega),ProductGroup02Tail25]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0224,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail24
theorem ProductGroup02Tail23 : product_segment ProductGroup02Vector 23 41 (by omega) = ProductNode0225 := by
  rw [product_segment_step _ 23 40 (by omega),ProductGroup02Tail24]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0225,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail23
theorem ProductGroup02Tail22 : product_segment ProductGroup02Vector 22 42 (by omega) = ProductNode0226 := by
  rw [product_segment_step _ 22 41 (by omega),ProductGroup02Tail23]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0226,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail22
theorem ProductGroup02Tail21 : product_segment ProductGroup02Vector 21 43 (by omega) = ProductNode0227 := by
  rw [product_segment_step _ 21 42 (by omega),ProductGroup02Tail22]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0227,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail21
theorem ProductGroup02Tail20 : product_segment ProductGroup02Vector 20 44 (by omega) = ProductNode0228 := by
  rw [product_segment_step _ 20 43 (by omega),ProductGroup02Tail21]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0228,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail20
theorem ProductGroup02Tail19 : product_segment ProductGroup02Vector 19 45 (by omega) = ProductNode0229 := by
  rw [product_segment_step _ 19 44 (by omega),ProductGroup02Tail20]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0229,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail19
theorem ProductGroup02Tail18 : product_segment ProductGroup02Vector 18 46 (by omega) = ProductNode0230 := by
  rw [product_segment_step _ 18 45 (by omega),ProductGroup02Tail19]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0230,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail18
theorem ProductGroup02Tail17 : product_segment ProductGroup02Vector 17 47 (by omega) = ProductNode0231 := by
  rw [product_segment_step _ 17 46 (by omega),ProductGroup02Tail18]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0231,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail17
theorem ProductGroup02Tail16 : product_segment ProductGroup02Vector 16 48 (by omega) = ProductNode0232 := by
  rw [product_segment_step _ 16 47 (by omega),ProductGroup02Tail17]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0232,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail16
theorem ProductGroup02Tail15 : product_segment ProductGroup02Vector 15 49 (by omega) = ProductNode0233 := by
  rw [product_segment_step _ 15 48 (by omega),ProductGroup02Tail16]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0233,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail15
theorem ProductGroup02Tail14 : product_segment ProductGroup02Vector 14 50 (by omega) = ProductNode0234 := by
  rw [product_segment_step _ 14 49 (by omega),ProductGroup02Tail15]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0234,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail14
theorem ProductGroup02Tail13 : product_segment ProductGroup02Vector 13 51 (by omega) = ProductNode0235 := by
  rw [product_segment_step _ 13 50 (by omega),ProductGroup02Tail14]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0235,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail13
theorem ProductGroup02Tail12 : product_segment ProductGroup02Vector 12 52 (by omega) = ProductNode0236 := by
  rw [product_segment_step _ 12 51 (by omega),ProductGroup02Tail13]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0236,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail12
theorem ProductGroup02Tail11 : product_segment ProductGroup02Vector 11 53 (by omega) = ProductNode0237 := by
  rw [product_segment_step _ 11 52 (by omega),ProductGroup02Tail12]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0237,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail11
theorem ProductGroup02Tail10 : product_segment ProductGroup02Vector 10 54 (by omega) = ProductNode0238 := by
  rw [product_segment_step _ 10 53 (by omega),ProductGroup02Tail11]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0238,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail10
theorem ProductGroup02Tail09 : product_segment ProductGroup02Vector 9 55 (by omega) = ProductNode0239 := by
  rw [product_segment_step _ 9 54 (by omega),ProductGroup02Tail10]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0239,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail09
theorem ProductGroup02Tail08 : product_segment ProductGroup02Vector 8 56 (by omega) = ProductNode0240 := by
  rw [product_segment_step _ 8 55 (by omega),ProductGroup02Tail09]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0240,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail08
theorem ProductGroup02Tail07 : product_segment ProductGroup02Vector 7 57 (by omega) = ProductNode0241 := by
  rw [product_segment_step _ 7 56 (by omega),ProductGroup02Tail08]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0241,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail07
theorem ProductGroup02Tail06 : product_segment ProductGroup02Vector 6 58 (by omega) = ProductNode0242 := by
  rw [product_segment_step _ 6 57 (by omega),ProductGroup02Tail07]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0242,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail06
theorem ProductGroup02Tail05 : product_segment ProductGroup02Vector 5 59 (by omega) = ProductNode0243 := by
  rw [product_segment_step _ 5 58 (by omega),ProductGroup02Tail06]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0243,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail05
theorem ProductGroup02Tail04 : product_segment ProductGroup02Vector 4 60 (by omega) = ProductNode0244 := by
  rw [product_segment_step _ 4 59 (by omega),ProductGroup02Tail05]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0244,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail04
theorem ProductGroup02Tail03 : product_segment ProductGroup02Vector 3 61 (by omega) = ProductNode0245 := by
  rw [product_segment_step _ 3 60 (by omega),ProductGroup02Tail04]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0245,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail03
theorem ProductGroup02Tail02 : product_segment ProductGroup02Vector 2 62 (by omega) = ProductNode0246 := by
  rw [product_segment_step _ 2 61 (by omega),ProductGroup02Tail03]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0246,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail02
theorem ProductGroup02Tail01 : product_segment ProductGroup02Vector 1 63 (by omega) = ProductNode0247 := by
  rw [product_segment_step _ 1 62 (by omega),ProductGroup02Tail02]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0247,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail01
theorem ProductGroup02Tail00 : product_segment ProductGroup02Vector 0 64 (by omega) = ProductNode0248 := by
  rw [product_segment_step _ 0 63 (by omega),ProductGroup02Tail01]
  simp only [AspisWeightsInactive.group,ProductGroup02Vector,ProductEqs,ProductNode0248,product_word_zero,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductGroup02Tail00
end AspisRefine.PinnedArithmetic
