import AspisPinnedTerminalHigh52
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh53Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 53) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 218439579 2065974998 1703660735 1616478881 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh53Checkpoint181
#print axioms TerminalHigh53Checkpoint181
theorem TerminalHigh53Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 53) via [1,1,1,1,1,1,1,1] = (word 700488051 993958527 347846533 1418671497 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh53Checkpoint185
#print axioms TerminalHigh53Checkpoint185
theorem TerminalHigh53Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 53) via [1,1,1,1] = (word 181219981 1393252564 316244845 468285284 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh53Checkpoint189
#print axioms TerminalHigh53Checkpoint189
theorem TerminalHigh53Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 53) via [1] = (word 29497371 1626744345 383016799 1933083369 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh53Checkpoint192
#print axioms TerminalHigh53Checkpoint192
theorem TerminalHigh53 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 53) via [] = (word 1995183668 858453794 251101810 347435551 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh53
#print axioms TerminalHigh53
terminal_cell TerminalHigh53 cell_key "high;53"
end AspisRefine.PinnedArithmetic
