import AspisPinnedTerminalMain13
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain14 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 14) via [] = (word 1341460540 1829418933 1250526226 1109626664 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain14
#print axioms TerminalMain14
terminal_cell TerminalMain14 cell_key "lane;14"
end AspisRefine.PinnedArithmetic
