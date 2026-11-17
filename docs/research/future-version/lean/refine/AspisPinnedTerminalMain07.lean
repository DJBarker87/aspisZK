import AspisPinnedTerminalMain06
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain07 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 7) via [] = (word 1186696483 1444973910 1665037232 491615180 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain07
#print axioms TerminalMain07
terminal_cell TerminalMain07 cell_key "lane;7"
end AspisRefine.PinnedArithmetic
