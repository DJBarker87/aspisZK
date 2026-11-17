import AspisPinnedTerminalMain17
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain18Checkpoint52 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 18) via [0,0,0] = (word 1951994015 1341097633 889610858 1459945997 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain18Checkpoint52
#print axioms TerminalMain18Checkpoint52
theorem TerminalMain18Checkpoint57 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 18) via [0,0,1,1] = (word 223480476 1014009014 696523369 1045172231 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain18Checkpoint57
#print axioms TerminalMain18Checkpoint57
theorem TerminalMain18Checkpoint64 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 18) via [0,1,1] = (word 1007064539 132929928 1972331639 1455349784 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain18Checkpoint64
#print axioms TerminalMain18Checkpoint64
theorem TerminalMain18Checkpoint71 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 18) via [1,1] = (word 625805101 197528860 1898835218 245017347 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain18Checkpoint71
#print axioms TerminalMain18Checkpoint71
theorem TerminalMain18 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 18) via [] = (word 1038428583 1410327817 653974306 767720748 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain18
#print axioms TerminalMain18
terminal_cell TerminalMain18 cell_key "lane;18"
end AspisRefine.PinnedArithmetic
