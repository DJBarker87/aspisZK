import AspisPinnedTerminalHigh30
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh31Checkpoint180 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 31) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 633248374 1720375376 1727325080 91532281 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh31Checkpoint180
#print axioms TerminalHigh31Checkpoint180
theorem TerminalHigh31Checkpoint184 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 31) via [1,1,1,1,1,1,1,1] = (word 429201119 1547239539 1679589311 55387798 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh31Checkpoint184
#print axioms TerminalHigh31Checkpoint184
theorem TerminalHigh31Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 31) via [1,1,1,1] = (word 823376020 2480085 1471415670 146359691 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh31Checkpoint188
#print axioms TerminalHigh31Checkpoint188
theorem TerminalHigh31 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 31) via [] = (word 1580952568 2110819163 221131850 859990132 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh31
#print axioms TerminalHigh31
terminal_cell TerminalHigh31 cell_key "high;31"
end AspisRefine.PinnedArithmetic
