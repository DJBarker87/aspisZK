import AspisPinnedTerminalHigh39
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh40Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 40) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1288735048 2136624498 1391197306 1571259521 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh40Checkpoint182
#print axioms TerminalHigh40Checkpoint182
theorem TerminalHigh40Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 40) via [1,1,1,1,1,1,1,1,1,1] = (word 1658213575 1846104124 1398785069 1929133267 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh40Checkpoint185
#print axioms TerminalHigh40Checkpoint185
theorem TerminalHigh40Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 40) via [1,1,1,1,1,1,1] = (word 1817497298 767373085 1635673281 1954846181 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh40Checkpoint188
#print axioms TerminalHigh40Checkpoint188
theorem TerminalHigh40Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 40) via [1,1,1,1] = (word 790816437 1900649066 1349341848 792611767 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh40Checkpoint191
#print axioms TerminalHigh40Checkpoint191
theorem TerminalHigh40Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 40) via [1] = (word 1730689978 319026428 65957335 1656739046 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh40Checkpoint194
#print axioms TerminalHigh40Checkpoint194
theorem TerminalHigh40 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 40) via [] = (word 425462877 1586911708 838888763 1277826337 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh40
#print axioms TerminalHigh40
terminal_cell TerminalHigh40 cell_key "high;40"
end AspisRefine.PinnedArithmetic
