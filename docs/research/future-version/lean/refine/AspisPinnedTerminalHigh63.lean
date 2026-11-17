import AspisPinnedTerminalHigh62
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh63Checkpoint179 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 63) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 752552315 1711785660 1724524770 760428711 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh63Checkpoint179
#print axioms TerminalHigh63Checkpoint179
theorem TerminalHigh63Checkpoint183 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 63) via [1,1,1,1,1,1,1,1] = (word 1635432876 621277243 1516966287 27706931 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh63Checkpoint183
#print axioms TerminalHigh63Checkpoint183
theorem TerminalHigh63Checkpoint187 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 63) via [1,1,1,1] = (word 443948835 1843898378 398221750 569230141 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh63Checkpoint187
#print axioms TerminalHigh63Checkpoint187
theorem TerminalHigh63 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 63) via [] = (word 1926352746 2124015105 1378804375 521575031 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh63
#print axioms TerminalHigh63
terminal_cell TerminalHigh63 cell_key "high;63"
end AspisRefine.PinnedArithmetic
