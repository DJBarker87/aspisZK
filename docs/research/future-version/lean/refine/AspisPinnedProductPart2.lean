import AspisPinnedProductChunk13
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
attribute [local irreducible] ProductNode0836 ProductNode0832 ProductNode0828 ProductNode0824 ProductNode0820 ProductNode0816 ProductNode0812 ProductNode0808 ProductNode0804 ProductNode0800
def ProductPoint1Factor0 : Fin 4 → WideExact := ![(ProductNode0927),(ProductNode0928),(ProductNode0929),(ProductNode0930)]
theorem ProductPoint1Factor0Shape : pointFactor ProductPoint1Vector 0 = ProductPoint1Factor0 := by
  funext t
  fin_cases t
  · simp only [ProductNode0925,ProductNode0926,ProductNode0927,ProductNode0928,ProductNode0929,ProductNode0930,ProductPoint1Factor0,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0925,ProductNode0926,ProductNode0927,ProductNode0928,ProductNode0929,ProductNode0930,ProductPoint1Factor0,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0925,ProductNode0926,ProductNode0927,ProductNode0928,ProductNode0929,ProductNode0930,ProductPoint1Factor0,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0925,ProductNode0926,ProductNode0927,ProductNode0928,ProductNode0929,ProductNode0930,ProductPoint1Factor0,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Factor0Shape
def ProductPoint1Factor1 : Fin 4 → WideExact := ![(ProductNode0933),(ProductNode0934),(ProductNode0935),(ProductNode0936)]
theorem ProductPoint1Factor1Shape : pointFactor ProductPoint1Vector 1 = ProductPoint1Factor1 := by
  funext t
  fin_cases t
  · simp only [ProductNode0931,ProductNode0932,ProductNode0933,ProductNode0934,ProductNode0935,ProductNode0936,ProductPoint1Factor1,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0931,ProductNode0932,ProductNode0933,ProductNode0934,ProductNode0935,ProductNode0936,ProductPoint1Factor1,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0931,ProductNode0932,ProductNode0933,ProductNode0934,ProductNode0935,ProductNode0936,ProductPoint1Factor1,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0931,ProductNode0932,ProductNode0933,ProductNode0934,ProductNode0935,ProductNode0936,ProductPoint1Factor1,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Factor1Shape
def ProductPoint1Factor2 : Fin 4 → WideExact := ![(ProductNode0939),(ProductNode0940),(ProductNode0941),(ProductNode0942)]
theorem ProductPoint1Factor2Shape : pointFactor ProductPoint1Vector 2 = ProductPoint1Factor2 := by
  funext t
  fin_cases t
  · simp only [ProductNode0937,ProductNode0938,ProductNode0939,ProductNode0940,ProductNode0941,ProductNode0942,ProductPoint1Factor2,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0937,ProductNode0938,ProductNode0939,ProductNode0940,ProductNode0941,ProductNode0942,ProductPoint1Factor2,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0937,ProductNode0938,ProductNode0939,ProductNode0940,ProductNode0941,ProductNode0942,ProductPoint1Factor2,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0937,ProductNode0938,ProductNode0939,ProductNode0940,ProductNode0941,ProductNode0942,ProductPoint1Factor2,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Factor2Shape
def ProductPoint1Factor3 : Fin 4 → WideExact := ![(ProductNode0945),(ProductNode0946),(ProductNode0947),(ProductNode0948)]
theorem ProductPoint1Factor3Shape : pointFactor ProductPoint1Vector 3 = ProductPoint1Factor3 := by
  funext t
  fin_cases t
  · simp only [ProductNode0943,ProductNode0944,ProductNode0945,ProductNode0946,ProductNode0947,ProductNode0948,ProductPoint1Factor3,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0943,ProductNode0944,ProductNode0945,ProductNode0946,ProductNode0947,ProductNode0948,ProductPoint1Factor3,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0943,ProductNode0944,ProductNode0945,ProductNode0946,ProductNode0947,ProductNode0948,ProductPoint1Factor3,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0943,ProductNode0944,ProductNode0945,ProductNode0946,ProductNode0947,ProductNode0948,ProductPoint1Factor3,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Factor3Shape
def ProductPoint1Factor4 : Fin 4 → WideExact := ![(ProductNode0951),(ProductNode0952),(ProductNode0953),(ProductNode0954)]
theorem ProductPoint1Factor4Shape : pointFactor ProductPoint1Vector 4 = ProductPoint1Factor4 := by
  funext t
  fin_cases t
  · simp only [ProductNode0949,ProductNode0950,ProductNode0951,ProductNode0952,ProductNode0953,ProductNode0954,ProductPoint1Factor4,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0949,ProductNode0950,ProductNode0951,ProductNode0952,ProductNode0953,ProductNode0954,ProductPoint1Factor4,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0949,ProductNode0950,ProductNode0951,ProductNode0952,ProductNode0953,ProductNode0954,ProductPoint1Factor4,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
  · simp only [ProductNode0949,ProductNode0950,ProductNode0951,ProductNode0952,ProductNode0953,ProductNode0954,ProductPoint1Factor4,ProductPoint1Vector,pointFactor,AspisR1.d18Tau,pairFactor,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Factor4Shape
theorem ProductPoint1Contraction0Shape : scalarFactor Opening0Point (ProductPoint1Factor0) = ProductNode0963 := by
  rw [product_scalar_shape]
  simp only [ProductNode0757,ProductNode0759,ProductNode0760,ProductNode0761,ProductNode0955,ProductNode0956,ProductNode0957,ProductNode0958,ProductNode0959,ProductNode0960,ProductNode0961,ProductNode0962,ProductNode0963,ProductPoint1Factor0,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Contraction0Shape
theorem ProductPoint1Contraction1Shape : scalarFactor Opening1Point (ProductPoint1Factor1) = ProductNode0972 := by
  rw [product_scalar_shape]
  simp only [ProductNode0756,ProductNode0770,ProductNode0771,ProductNode0772,ProductNode0964,ProductNode0965,ProductNode0966,ProductNode0967,ProductNode0968,ProductNode0969,ProductNode0970,ProductNode0971,ProductNode0972,ProductPoint1Factor1,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Contraction1Shape
theorem ProductPoint1Contraction2Shape : digitDot (RingHom.id WideExact) (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (ProductPoint1Factor2) = ProductNode0981 := by
  rw [product_digit_shape]
  simp only [ProductNode0000,ProductNode0001,ProductNode0886,ProductNode0887,ProductNode0888,ProductNode0889,ProductNode0890,ProductNode0891,ProductNode0974,ProductNode0975,ProductNode0976,ProductNode0977,ProductNode0978,ProductNode0979,ProductNode0980,ProductNode0981,ProductPoint1Factor2,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Contraction2Shape
theorem ProductPoint1Contraction3Shape : digitDot (RingHom.id WideExact) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (ProductPoint1Factor3) = ProductNode0990 := by
  rw [product_digit_shape]
  simp only [ProductNode0002,ProductNode0003,ProductNode0901,ProductNode0902,ProductNode0903,ProductNode0904,ProductNode0905,ProductNode0906,ProductNode0983,ProductNode0984,ProductNode0985,ProductNode0986,ProductNode0987,ProductNode0988,ProductNode0989,ProductNode0990,ProductPoint1Factor3,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Contraction3Shape
theorem ProductPoint1Contraction4Shape : digitDot (RingHom.id WideExact) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) (ProductPoint1Factor4) = ProductNode0999 := by
  rw [product_digit_shape]
  simp only [ProductNode0004,ProductNode0005,ProductNode0006,ProductNode0007,ProductNode0038,ProductNode0069,ProductNode0070,ProductNode0101,ProductNode0992,ProductNode0993,ProductNode0994,ProductNode0995,ProductNode0996,ProductNode0997,ProductNode0998,ProductNode0999,ProductPoint1Factor4,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Contraction4Shape
theorem ProductPart2Shape : pointMle (RingHom.id WideExact) Opening0Point Opening1Point (SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1) (LiteralOpeningView.eK Final00Point) (LiteralOpeningView.eK Final01Point) (LiteralOpeningView.eK Final02Point) (LiteralOpeningView.eK Final03Point) (LiteralOpeningView.eK Final04Point) (LiteralOpeningView.eK Final05Point) = ProductNode1000 := by
  rw [ProductPoint1Shape]
  unfold pointMle
  rw [ProductPoint1Factor0Shape,ProductPoint1Factor1Shape,ProductPoint1Factor2Shape,ProductPoint1Factor3Shape,ProductPoint1Factor4Shape]
  rw [ProductPoint1Contraction0Shape,ProductPoint1Contraction1Shape,ProductPoint1Contraction2Shape,ProductPoint1Contraction3Shape,ProductPoint1Contraction4Shape]
  simp only [ProductNode0973,ProductNode0982,ProductNode0991,ProductNode1000,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPart2Shape
end AspisRefine.PinnedArithmetic
