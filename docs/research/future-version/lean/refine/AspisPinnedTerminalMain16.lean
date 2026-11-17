import AspisPinnedTerminalMain15
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain16Checkpoint78 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 16) via [0,0,1,1] = (word 1223930997 485726629 205377491 797788763 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain16Checkpoint78
#print axioms TerminalMain16Checkpoint78
theorem TerminalMain16Checkpoint85 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 16) via [0,1,1] = (word 642949520 788141360 121459686 1270737058 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain16Checkpoint85
#print axioms TerminalMain16Checkpoint85
theorem TerminalMain16Checkpoint92 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 16) via [1,1] = (word 1417447879 441449261 1367758560 2060278813 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain16Checkpoint92
#print axioms TerminalMain16Checkpoint92
theorem TerminalMain16 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 16) via [] = (word 1424053304 866805698 1497469384 1777516471 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain16
#print axioms TerminalMain16
terminal_cell TerminalMain16 cell_key "lane;16"
end AspisRefine.PinnedArithmetic
