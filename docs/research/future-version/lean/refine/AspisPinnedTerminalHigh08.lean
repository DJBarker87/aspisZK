import AspisPinnedTerminalHigh07
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh08Checkpoint183 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 8) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1903955822 1880517719 1348179728 1820526712 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh08Checkpoint183
#print axioms TerminalHigh08Checkpoint183
theorem TerminalHigh08Checkpoint186 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 8) via [1,1,1,1,1,1,1,1,1,1] = (word 721482012 1383156337 1480175383 2049741257 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh08Checkpoint186
#print axioms TerminalHigh08Checkpoint186
theorem TerminalHigh08Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 8) via [1,1,1,1,1,1,1] = (word 45360880 1467414702 72745713 653473785 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh08Checkpoint189
#print axioms TerminalHigh08Checkpoint189
theorem TerminalHigh08Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 8) via [1,1,1,1] = (word 396650474 1302173559 1915239342 1847130984 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh08Checkpoint192
#print axioms TerminalHigh08Checkpoint192
theorem TerminalHigh08Checkpoint195 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 8) via [1] = (word 912425574 1050284491 607285402 71950967 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh08Checkpoint195
#print axioms TerminalHigh08Checkpoint195
theorem TerminalHigh08 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 8) via [] = (word 807130060 701764348 324259265 65505246 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh08
#print axioms TerminalHigh08
terminal_cell TerminalHigh08 cell_key "high;8"
end AspisRefine.PinnedArithmetic
