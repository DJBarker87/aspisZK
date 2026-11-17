import AspisPinnedTerminalHigh40
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh41Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 41) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 828623675 2061205577 1602909730 2123619513 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh41Checkpoint182
#print axioms TerminalHigh41Checkpoint182
theorem TerminalHigh41Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 41) via [1,1,1,1,1,1,1,1,1] = (word 1100237454 311165497 201150866 1042208536 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh41Checkpoint185
#print axioms TerminalHigh41Checkpoint185
theorem TerminalHigh41Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 41) via [1,1,1,1,1,1] = (word 1861241018 98080414 587593991 58822194 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh41Checkpoint188
#print axioms TerminalHigh41Checkpoint188
theorem TerminalHigh41Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 41) via [1,1,1] = (word 1825713808 558769103 1677951819 1000667119 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh41Checkpoint191
#print axioms TerminalHigh41Checkpoint191
theorem TerminalHigh41 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 41) via [] = (word 1222482893 992974886 1845472435 704004409 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh41
#print axioms TerminalHigh41
terminal_cell TerminalHigh41 cell_key "high;41"
end AspisRefine.PinnedArithmetic
