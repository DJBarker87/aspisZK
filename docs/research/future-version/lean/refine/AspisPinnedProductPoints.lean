import AspisPinnedProductChunk13
import AspisPinnedProductFactorShapes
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
theorem ProductCarry00Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 0 = (word 1 0 0 0 0 0 0 0) := by rw [R0P.SemSource.succCarry,product_word_one]
#print axioms ProductCarry00Shape
theorem ProductCarry01Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 1 = ProductNode0798 := by
  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨9,by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 0 = _
  rw [ProductCarry00Shape,ProductAlphaAt]
  simp only [ProductNode0798,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCarry01Shape
theorem ProductCarry02Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 2 = ProductNode0802 := by
  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨8,by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 1 = _
  rw [ProductCarry01Shape,ProductAlphaAt]
  simp only [ProductNode0802,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCarry02Shape
theorem ProductCarry03Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 3 = ProductNode0806 := by
  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨7,by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 2 = _
  rw [ProductCarry02Shape,ProductAlphaAt]
  simp only [ProductNode0806,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCarry03Shape
theorem ProductCarry04Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 4 = ProductNode0810 := by
  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨6,by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 3 = _
  rw [ProductCarry03Shape,ProductAlphaAt]
  simp only [ProductNode0810,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCarry04Shape
theorem ProductCarry05Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 5 = ProductNode0814 := by
  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨5,by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 4 = _
  rw [ProductCarry04Shape,ProductAlphaAt]
  simp only [ProductNode0814,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCarry05Shape
theorem ProductCarry06Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 6 = ProductNode0818 := by
  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨4,by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 5 = _
  rw [ProductCarry05Shape,ProductAlphaAt]
  simp only [ProductNode0818,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCarry06Shape
theorem ProductCarry07Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 7 = ProductNode0822 := by
  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨3,by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 6 = _
  rw [ProductCarry06Shape,ProductAlphaAt]
  simp only [ProductNode0822,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCarry07Shape
theorem ProductCarry08Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 8 = ProductNode0826 := by
  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨2,by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 7 = _
  rw [ProductCarry07Shape,ProductAlphaAt]
  simp only [ProductNode0826,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCarry08Shape
theorem ProductCarry09Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 9 = ProductNode0830 := by
  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨1,by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 8 = _
  rw [ProductCarry08Shape,ProductAlphaAt]
  simp only [ProductNode0830,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductCarry09Shape
theorem ProductPoint0Coordinate00 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨0,by omega⟩ = (TerminalChallenges ⟨15,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨0,by omega⟩ = _
  exact ProductAlphaAt ⟨0,by omega⟩
#print axioms ProductPoint0Coordinate00
theorem ProductPoint0Coordinate01 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨1,by omega⟩ = (TerminalChallenges ⟨16,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨1,by omega⟩ = _
  exact ProductAlphaAt ⟨1,by omega⟩
#print axioms ProductPoint0Coordinate01
theorem ProductPoint0Coordinate02 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨2,by omega⟩ = (TerminalChallenges ⟨17,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨2,by omega⟩ = _
  exact ProductAlphaAt ⟨2,by omega⟩
#print axioms ProductPoint0Coordinate02
theorem ProductPoint0Coordinate03 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨3,by omega⟩ = (TerminalChallenges ⟨18,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨3,by omega⟩ = _
  exact ProductAlphaAt ⟨3,by omega⟩
#print axioms ProductPoint0Coordinate03
theorem ProductPoint0Coordinate04 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨4,by omega⟩ = (TerminalChallenges ⟨19,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨4,by omega⟩ = _
  exact ProductAlphaAt ⟨4,by omega⟩
#print axioms ProductPoint0Coordinate04
theorem ProductPoint0Coordinate05 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨5,by omega⟩ = (TerminalChallenges ⟨20,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨5,by omega⟩ = _
  exact ProductAlphaAt ⟨5,by omega⟩
#print axioms ProductPoint0Coordinate05
theorem ProductPoint0Coordinate06 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨6,by omega⟩ = (TerminalChallenges ⟨21,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨6,by omega⟩ = _
  exact ProductAlphaAt ⟨6,by omega⟩
#print axioms ProductPoint0Coordinate06
theorem ProductPoint0Coordinate07 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨7,by omega⟩ = (TerminalChallenges ⟨22,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨7,by omega⟩ = _
  exact ProductAlphaAt ⟨7,by omega⟩
#print axioms ProductPoint0Coordinate07
theorem ProductPoint0Coordinate08 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨8,by omega⟩ = (TerminalChallenges ⟨23,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨8,by omega⟩ = _
  exact ProductAlphaAt ⟨8,by omega⟩
#print axioms ProductPoint0Coordinate08
theorem ProductPoint0Coordinate09 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 ⟨9,by omega⟩ = (TerminalChallenges ⟨24,by omega⟩) := by
  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨9,by omega⟩ = _
  exact ProductAlphaAt ⟨9,by omega⟩
#print axioms ProductPoint0Coordinate09
def ProductPoint0Vector : Fin 10 → WideExact := ![(TerminalChallenges ⟨15,by omega⟩),(TerminalChallenges ⟨16,by omega⟩),(TerminalChallenges ⟨17,by omega⟩),(TerminalChallenges ⟨18,by omega⟩),(TerminalChallenges ⟨19,by omega⟩),(TerminalChallenges ⟨20,by omega⟩),(TerminalChallenges ⟨21,by omega⟩),(TerminalChallenges ⟨22,by omega⟩),(TerminalChallenges ⟨23,by omega⟩),(TerminalChallenges ⟨24,by omega⟩)]
theorem ProductPoint0Shape : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 0 = ProductPoint0Vector := by
  funext j
  fin_cases j
  · exact ProductPoint0Coordinate00
  · exact ProductPoint0Coordinate01
  · exact ProductPoint0Coordinate02
  · exact ProductPoint0Coordinate03
  · exact ProductPoint0Coordinate04
  · exact ProductPoint0Coordinate05
  · exact ProductPoint0Coordinate06
  · exact ProductPoint0Coordinate07
  · exact ProductPoint0Coordinate08
  · exact ProductPoint0Coordinate09
#print axioms ProductPoint0Shape
theorem ProductPoint1Coordinate00 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨0,by omega⟩ = (ProductNode0836) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨0,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry09Shape,ProductAlphaAt]
  simp only [ProductNode0833,ProductNode0834,ProductNode0835,ProductNode0836,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate00
theorem ProductPoint1Coordinate01 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨1,by omega⟩ = (ProductNode0832) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨1,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry08Shape,ProductAlphaAt]
  simp only [ProductNode0829,ProductNode0830,ProductNode0831,ProductNode0832,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate01
theorem ProductPoint1Coordinate02 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨2,by omega⟩ = (ProductNode0828) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨2,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry07Shape,ProductAlphaAt]
  simp only [ProductNode0825,ProductNode0826,ProductNode0827,ProductNode0828,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate02
theorem ProductPoint1Coordinate03 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨3,by omega⟩ = (ProductNode0824) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨3,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry06Shape,ProductAlphaAt]
  simp only [ProductNode0821,ProductNode0822,ProductNode0823,ProductNode0824,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate03
theorem ProductPoint1Coordinate04 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨4,by omega⟩ = (ProductNode0820) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨4,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry05Shape,ProductAlphaAt]
  simp only [ProductNode0817,ProductNode0818,ProductNode0819,ProductNode0820,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate04
theorem ProductPoint1Coordinate05 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨5,by omega⟩ = (ProductNode0816) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨5,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry04Shape,ProductAlphaAt]
  simp only [ProductNode0813,ProductNode0814,ProductNode0815,ProductNode0816,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate05
theorem ProductPoint1Coordinate06 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨6,by omega⟩ = (ProductNode0812) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨6,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry03Shape,ProductAlphaAt]
  simp only [ProductNode0809,ProductNode0810,ProductNode0811,ProductNode0812,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate06
theorem ProductPoint1Coordinate07 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨7,by omega⟩ = (ProductNode0808) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨7,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry02Shape,ProductAlphaAt]
  simp only [ProductNode0805,ProductNode0806,ProductNode0807,ProductNode0808,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate07
theorem ProductPoint1Coordinate08 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨8,by omega⟩ = (ProductNode0804) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨8,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry01Shape,ProductAlphaAt]
  simp only [ProductNode0801,ProductNode0802,ProductNode0803,ProductNode0804,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate08
theorem ProductPoint1Coordinate09 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 ⟨9,by omega⟩ = (ProductNode0800) := by
  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨9,by omega⟩ = _
  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry00Shape,ProductAlphaAt]
  simp only [ProductNode0797,ProductNode0798,ProductNode0799,ProductNode0800,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint1Coordinate09
def ProductPoint1Vector : Fin 10 → WideExact := ![(ProductNode0836),(ProductNode0832),(ProductNode0828),(ProductNode0824),(ProductNode0820),(ProductNode0816),(ProductNode0812),(ProductNode0808),(ProductNode0804),(ProductNode0800)]
theorem ProductPoint1Shape : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 1 = ProductPoint1Vector := by
  funext j
  fin_cases j
  · exact ProductPoint1Coordinate00
  · exact ProductPoint1Coordinate01
  · exact ProductPoint1Coordinate02
  · exact ProductPoint1Coordinate03
  · exact ProductPoint1Coordinate04
  · exact ProductPoint1Coordinate05
  · exact ProductPoint1Coordinate06
  · exact ProductPoint1Coordinate07
  · exact ProductPoint1Coordinate08
  · exact ProductPoint1Coordinate09
#print axioms ProductPoint1Shape
theorem ProductPoint2Coordinate00 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨0,by omega⟩ = (TerminalChallenges ⟨15,by omega⟩) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨0,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate00
theorem ProductPoint2Coordinate01 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨1,by omega⟩ = (TerminalChallenges ⟨16,by omega⟩) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨1,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate01
theorem ProductPoint2Coordinate02 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨2,by omega⟩ = (TerminalChallenges ⟨17,by omega⟩) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨2,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate02
theorem ProductPoint2Coordinate03 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨3,by omega⟩ = (TerminalChallenges ⟨18,by omega⟩) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨3,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate03
theorem ProductPoint2Coordinate04 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨4,by omega⟩ = (TerminalChallenges ⟨19,by omega⟩) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨4,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate04
theorem ProductPoint2Coordinate05 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨5,by omega⟩ = (TerminalChallenges ⟨20,by omega⟩) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨5,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate05
theorem ProductPoint2Coordinate06 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨6,by omega⟩ = (ProductNode0862) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨6,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,ProductNode0862,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate06
theorem ProductPoint2Coordinate07 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨7,by omega⟩ = (ProductNode0861) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨7,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,ProductNode0861,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate07
theorem ProductPoint2Coordinate08 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨8,by omega⟩ = (TerminalChallenges ⟨23,by omega⟩) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨8,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate08
theorem ProductPoint2Coordinate09 : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 ⟨9,by omega⟩ = (TerminalChallenges ⟨24,by omega⟩) := by
  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨9,by omega⟩ = _
  simp only [R0P.SemSource.xor12Point,ProductAlphaAt,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPoint2Coordinate09
def ProductPoint2Vector : Fin 10 → WideExact := ![(TerminalChallenges ⟨15,by omega⟩),(TerminalChallenges ⟨16,by omega⟩),(TerminalChallenges ⟨17,by omega⟩),(TerminalChallenges ⟨18,by omega⟩),(TerminalChallenges ⟨19,by omega⟩),(TerminalChallenges ⟨20,by omega⟩),(ProductNode0862),(ProductNode0861),(TerminalChallenges ⟨23,by omega⟩),(TerminalChallenges ⟨24,by omega⟩)]
theorem ProductPoint2Shape : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) 2 = ProductPoint2Vector := by
  funext j
  fin_cases j
  · exact ProductPoint2Coordinate00
  · exact ProductPoint2Coordinate01
  · exact ProductPoint2Coordinate02
  · exact ProductPoint2Coordinate03
  · exact ProductPoint2Coordinate04
  · exact ProductPoint2Coordinate05
  · exact ProductPoint2Coordinate06
  · exact ProductPoint2Coordinate07
  · exact ProductPoint2Coordinate08
  · exact ProductPoint2Coordinate09
#print axioms ProductPoint2Shape
end AspisRefine.PinnedArithmetic
