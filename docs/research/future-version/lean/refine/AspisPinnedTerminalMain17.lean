import AspisPinnedTerminalMain16
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain17Checkpoint52 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 17) via [0,0,0] = (word 2036788323 674003095 984568275 1560118604 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain17Checkpoint52
#print axioms TerminalMain17Checkpoint52
theorem TerminalMain17Checkpoint57 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 17) via [0,0,1,1] = (word 274545113 1978738438 34474787 1682048193 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain17Checkpoint57
#print axioms TerminalMain17Checkpoint57
theorem TerminalMain17Checkpoint64 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 17) via [0,1,1] = (word 107831208 1198980067 1433118108 183946532 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain17Checkpoint64
#print axioms TerminalMain17Checkpoint64
theorem TerminalMain17Checkpoint71 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 17) via [1,1] = (word 1045375365 1058355814 1940199909 2106353459 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain17Checkpoint71
#print axioms TerminalMain17Checkpoint71
theorem TerminalMain17 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 17) via [] = (word 882400036 228638445 499479123 1691465176 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain17
#print axioms TerminalMain17
terminal_cell TerminalMain17 cell_key "lane;17"
end AspisRefine.PinnedArithmetic
