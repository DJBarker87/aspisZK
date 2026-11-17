import AspisPinnedTerminalHigh51
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh52Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 52) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1894278351 1004560191 1030114541 2120635481 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh52Checkpoint182
#print axioms TerminalHigh52Checkpoint182
theorem TerminalHigh52Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 52) via [1,1,1,1,1,1,1,1,1] = (word 670556363 358634387 971786962 2146945939 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh52Checkpoint185
#print axioms TerminalHigh52Checkpoint185
theorem TerminalHigh52Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 52) via [1,1,1,1,1,1] = (word 922195383 1884756870 1764534699 521427620 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh52Checkpoint188
#print axioms TerminalHigh52Checkpoint188
theorem TerminalHigh52Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 52) via [1,1,1] = (word 1707217571 1581246385 879531159 406804811 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh52Checkpoint191
#print axioms TerminalHigh52Checkpoint191
theorem TerminalHigh52 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 52) via [] = (word 514409718 71515666 13532528 1474307580 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh52
#print axioms TerminalHigh52
terminal_cell TerminalHigh52 cell_key "high;52"
end AspisRefine.PinnedArithmetic
