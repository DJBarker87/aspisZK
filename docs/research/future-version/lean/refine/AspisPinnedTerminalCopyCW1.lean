import AspisPinnedTerminalCopyCW0
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalCopyCW1 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.consumerWeights 1) via [] = (word 1151452263 189518954 969356765 1102807274 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyCW1
#print axioms TerminalCopyCW1
end AspisRefine.PinnedArithmetic
