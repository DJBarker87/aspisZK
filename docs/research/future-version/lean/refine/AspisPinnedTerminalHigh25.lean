import AspisPinnedTerminalHigh24
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh25Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 25) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 253703347 549769561 1228290318 1655406670 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh25Checkpoint182
#print axioms TerminalHigh25Checkpoint182
theorem TerminalHigh25Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 25) via [1,1,1,1,1,1,1,1,1] = (word 1993584371 813616171 1839761544 152162313 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh25Checkpoint185
#print axioms TerminalHigh25Checkpoint185
theorem TerminalHigh25Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 25) via [1,1,1,1,1,1] = (word 299355585 416758378 1671918026 334328291 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh25Checkpoint188
#print axioms TerminalHigh25Checkpoint188
theorem TerminalHigh25Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 25) via [1,1,1] = (word 100043419 706143042 1793947596 631484244 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh25Checkpoint191
#print axioms TerminalHigh25Checkpoint191
theorem TerminalHigh25 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 25) via [] = (word 626526583 365407662 22044259 1287103805 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh25
#print axioms TerminalHigh25
terminal_cell TerminalHigh25 cell_key "high;25"
end AspisRefine.PinnedArithmetic
