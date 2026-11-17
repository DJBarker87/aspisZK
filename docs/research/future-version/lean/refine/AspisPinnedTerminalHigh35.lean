import AspisPinnedTerminalHigh34
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh35Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 35) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 815893059 1654696497 1422661759 508336752 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh35Checkpoint182
#print axioms TerminalHigh35Checkpoint182
theorem TerminalHigh35Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 35) via [1,1,1,1,1,1,1,1,1] = (word 2140629188 356430432 17855913 1895057583 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh35Checkpoint185
#print axioms TerminalHigh35Checkpoint185
theorem TerminalHigh35Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 35) via [1,1,1,1,1,1] = (word 1877114465 1322234785 767541584 2087342310 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh35Checkpoint188
#print axioms TerminalHigh35Checkpoint188
theorem TerminalHigh35Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 35) via [1,1,1] = (word 1140971001 36633759 87887446 2025544837 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh35Checkpoint191
#print axioms TerminalHigh35Checkpoint191
theorem TerminalHigh35 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 35) via [] = (word 1136761187 48151388 1673599624 540937916 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh35
#print axioms TerminalHigh35
terminal_cell TerminalHigh35 cell_key "high;35"
end AspisRefine.PinnedArithmetic
