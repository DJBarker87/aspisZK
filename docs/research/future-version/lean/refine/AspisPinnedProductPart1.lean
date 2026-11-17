import AspisPinnedProductChunk12
import AspisPinnedProductPoints
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] AspisR1.RoundPairing.quarter Inv.inv
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
attribute [local irreducible] 
def ProductPoint0Factor0 : Fin 4 → WideExact := ![(ProductNode0839),(ProductNode0840),(ProductNode0841),(ProductNode0842)]
theorem ProductPoint0Factor0Shape : pointFactor ProductPoint0Vector 0 = ProductPoint0Factor0 := by
  funext t
  fin_cases t
  · simp only [ProductNode0837,ProductNode0838,ProductNode0839,ProductNode0840,ProductNode0841,ProductNode0842,ProductPoint0Factor0,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0837,ProductNode0838,ProductNode0839,ProductNode0840,ProductNode0841,ProductNode0842,ProductPoint0Factor0,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0837,ProductNode0838,ProductNode0839,ProductNode0840,ProductNode0841,ProductNode0842,ProductPoint0Factor0,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0837,ProductNode0838,ProductNode0839,ProductNode0840,ProductNode0841,ProductNode0842,ProductPoint0Factor0,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Factor0Shape
def ProductPoint0Factor1 : Fin 4 → WideExact := ![(ProductNode0845),(ProductNode0846),(ProductNode0847),(ProductNode0848)]
theorem ProductPoint0Factor1Shape : pointFactor ProductPoint0Vector 1 = ProductPoint0Factor1 := by
  funext t
  fin_cases t
  · simp only [ProductNode0843,ProductNode0844,ProductNode0845,ProductNode0846,ProductNode0847,ProductNode0848,ProductPoint0Factor1,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0843,ProductNode0844,ProductNode0845,ProductNode0846,ProductNode0847,ProductNode0848,ProductPoint0Factor1,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0843,ProductNode0844,ProductNode0845,ProductNode0846,ProductNode0847,ProductNode0848,ProductPoint0Factor1,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0843,ProductNode0844,ProductNode0845,ProductNode0846,ProductNode0847,ProductNode0848,ProductPoint0Factor1,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Factor1Shape
def ProductPoint0Factor2 : Fin 4 → WideExact := ![(ProductNode0851),(ProductNode0852),(ProductNode0853),(ProductNode0854)]
theorem ProductPoint0Factor2Shape : pointFactor ProductPoint0Vector 2 = ProductPoint0Factor2 := by
  funext t
  fin_cases t
  · simp only [ProductNode0849,ProductNode0850,ProductNode0851,ProductNode0852,ProductNode0853,ProductNode0854,ProductPoint0Factor2,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0849,ProductNode0850,ProductNode0851,ProductNode0852,ProductNode0853,ProductNode0854,ProductPoint0Factor2,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0849,ProductNode0850,ProductNode0851,ProductNode0852,ProductNode0853,ProductNode0854,ProductPoint0Factor2,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0849,ProductNode0850,ProductNode0851,ProductNode0852,ProductNode0853,ProductNode0854,ProductPoint0Factor2,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Factor2Shape
def ProductPoint0Factor3 : Fin 4 → WideExact := ![(ProductNode0857),(ProductNode0858),(ProductNode0859),(ProductNode0860)]
theorem ProductPoint0Factor3Shape : pointFactor ProductPoint0Vector 3 = ProductPoint0Factor3 := by
  funext t
  fin_cases t
  · simp only [ProductNode0855,ProductNode0856,ProductNode0857,ProductNode0858,ProductNode0859,ProductNode0860,ProductPoint0Factor3,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0855,ProductNode0856,ProductNode0857,ProductNode0858,ProductNode0859,ProductNode0860,ProductPoint0Factor3,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0855,ProductNode0856,ProductNode0857,ProductNode0858,ProductNode0859,ProductNode0860,ProductPoint0Factor3,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0855,ProductNode0856,ProductNode0857,ProductNode0858,ProductNode0859,ProductNode0860,ProductPoint0Factor3,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Factor3Shape
def ProductPoint0Factor4 : Fin 4 → WideExact := ![(ProductNode0863),(ProductNode0864),(ProductNode0865),(ProductNode0866)]
theorem ProductPoint0Factor4Shape : pointFactor ProductPoint0Vector 4 = ProductPoint0Factor4 := by
  funext t
  fin_cases t
  · simp only [ProductNode0861,ProductNode0862,ProductNode0863,ProductNode0864,ProductNode0865,ProductNode0866,ProductPoint0Factor4,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0861,ProductNode0862,ProductNode0863,ProductNode0864,ProductNode0865,ProductNode0866,ProductPoint0Factor4,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0861,ProductNode0862,ProductNode0863,ProductNode0864,ProductNode0865,ProductNode0866,ProductPoint0Factor4,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0861,ProductNode0862,ProductNode0863,ProductNode0864,ProductNode0865,ProductNode0866,ProductPoint0Factor4,ProductPoint0Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Factor4Shape
theorem ProductPoint0Contraction0Shape : scalarFactor Opening0Point (ProductPoint0Factor0) = ProductNode0875 := by
  rw [product_scalar_shape]
  simp only [ProductNode0757,ProductNode0759,ProductNode0760,ProductNode0761,ProductNode0867,ProductNode0868,ProductNode0869,ProductNode0870,ProductNode0871,ProductNode0872,ProductNode0873,ProductNode0874,ProductNode0875,ProductPoint0Factor0,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Contraction0Shape
theorem ProductPoint0Contraction1Shape : scalarFactor Opening1Point (ProductPoint0Factor1) = ProductNode0884 := by
  rw [product_scalar_shape]
  simp only [ProductNode0756,ProductNode0770,ProductNode0771,ProductNode0772,ProductNode0876,ProductNode0877,ProductNode0878,ProductNode0879,ProductNode0880,ProductNode0881,ProductNode0882,ProductNode0883,ProductNode0884,ProductPoint0Factor1,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Contraction1Shape
theorem ProductPoint0Contraction2Shape : digitDot (RingHom.id WideExact) (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (ProductPoint0Factor2) = ProductNode0899 := by
  rw [product_digit_shape]
  simp only [ProductNode0000,ProductNode0001,ProductNode0886,ProductNode0887,ProductNode0888,ProductNode0889,ProductNode0890,ProductNode0891,ProductNode0892,ProductNode0893,ProductNode0894,ProductNode0895,ProductNode0896,ProductNode0897,ProductNode0898,ProductNode0899,ProductPoint0Factor2,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Contraction2Shape
theorem ProductPoint0Contraction3Shape : digitDot (RingHom.id WideExact) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (ProductPoint0Factor3) = ProductNode0914 := by
  rw [product_digit_shape]
  simp only [ProductNode0002,ProductNode0003,ProductNode0901,ProductNode0902,ProductNode0903,ProductNode0904,ProductNode0905,ProductNode0906,ProductNode0907,ProductNode0908,ProductNode0909,ProductNode0910,ProductNode0911,ProductNode0912,ProductNode0913,ProductNode0914,ProductPoint0Factor3,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Contraction3Shape
theorem ProductPoint0Contraction4Shape : digitDot (RingHom.id WideExact) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) (ProductPoint0Factor4) = ProductNode0923 := by
  rw [product_digit_shape]
  simp only [ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0038,ProductNode0069,ProductNode0070,ProductNode0101,ProductNode0916,ProductNode0917,ProductNode0918,ProductNode0919,ProductNode0920,ProductNode0921,ProductNode0922,ProductNode0923,ProductPoint0Factor4,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint0Contraction4Shape
theorem ProductPart1Shape : pointMle (RingHom.id WideExact) Opening0Point Opening1Point (SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0) (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) = ProductNode0924 := by
  rw [ProductPoint0Shape]
  unfold pointMle
  rw [ProductPoint0Factor0Shape,ProductPoint0Factor1Shape,ProductPoint0Factor2Shape,ProductPoint0Factor3Shape,ProductPoint0Factor4Shape]
  rw [ProductPoint0Contraction0Shape,ProductPoint0Contraction1Shape,ProductPoint0Contraction2Shape,ProductPoint0Contraction3Shape,ProductPoint0Contraction4Shape]
  simp only [ProductNode0885,ProductNode0900,ProductNode0915,ProductNode0924,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPart1Shape
end AspisRefine.PinnedArithmetic
