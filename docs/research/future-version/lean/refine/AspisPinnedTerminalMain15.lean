import AspisPinnedTerminalMain14
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain15 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 15) via [] = (word 993958661 1999021844 1581316306 1360004252 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain15
#print axioms TerminalMain15
terminal_cell TerminalMain15 cell_key "lane;15"
end AspisRefine.PinnedArithmetic
