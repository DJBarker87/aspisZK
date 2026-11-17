import AspisPinnedTerminalCopyCV0
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalCopyCV1 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.consumerValues 1) via [] = (word 236731256 30553696 1541664375 1873984418 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyCV1
#print axioms TerminalCopyCV1
end AspisRefine.PinnedArithmetic
