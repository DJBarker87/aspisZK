import AspisPinnedTerminalHigh44
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh45Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 45) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1771257492 116542235 389833858 1979291344 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh45Checkpoint181
#print axioms TerminalHigh45Checkpoint181
theorem TerminalHigh45Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 45) via [1,1,1,1,1,1,1,1] = (word 1658160164 216448037 321576579 244926101 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh45Checkpoint185
#print axioms TerminalHigh45Checkpoint185
theorem TerminalHigh45Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 45) via [1,1,1,1] = (word 1357655262 1860873305 1589790212 1630267218 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh45Checkpoint189
#print axioms TerminalHigh45Checkpoint189
theorem TerminalHigh45Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 45) via [1] = (word 158494988 1022043351 708614886 1184713003 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh45Checkpoint192
#print axioms TerminalHigh45Checkpoint192
theorem TerminalHigh45 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 45) via [] = (word 2041408287 595357366 203646057 447308511 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh45
#print axioms TerminalHigh45
terminal_cell TerminalHigh45 cell_key "high;45"
end AspisRefine.PinnedArithmetic
