import AspisPinnedTerminalHigh46
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh47Checkpoint180 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 47) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 331211543 1174569318 776636315 305442530 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh47Checkpoint180
#print axioms TerminalHigh47Checkpoint180
theorem TerminalHigh47Checkpoint184 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 47) via [1,1,1,1,1,1,1,1] = (word 1994692974 295660288 746237814 1156656399 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh47Checkpoint184
#print axioms TerminalHigh47Checkpoint184
theorem TerminalHigh47Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 47) via [1,1,1,1] = (word 861922720 628765662 203381595 2037277736 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh47Checkpoint188
#print axioms TerminalHigh47Checkpoint188
theorem TerminalHigh47 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 47) via [] = (word 939283785 1369815555 600211487 1512777027 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh47
#print axioms TerminalHigh47
terminal_cell TerminalHigh47 cell_key "high;47"
end AspisRefine.PinnedArithmetic
