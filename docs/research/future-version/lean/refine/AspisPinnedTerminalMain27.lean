import AspisPinnedTerminalMain26
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain27Checkpoint58 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 27) via [0,0] = (word 1847410153 1545281607 2123357494 2108478276 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain27Checkpoint58
#print axioms TerminalMain27Checkpoint58
theorem TerminalMain27 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 27) via [] = (word 1847410153 1545281607 2123357494 2108478276 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain27
#print axioms TerminalMain27
terminal_cell TerminalMain27 cell_key "lane;27"
end AspisRefine.PinnedArithmetic
