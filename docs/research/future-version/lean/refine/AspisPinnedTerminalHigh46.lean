import AspisPinnedTerminalHigh45
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh46Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 46) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 179401551 488941125 1262357341 160996056 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh46Checkpoint181
#print axioms TerminalHigh46Checkpoint181
theorem TerminalHigh46Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 46) via [1,1,1,1,1,1,1,1] = (word 247654984 526659924 537084225 1217606739 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh46Checkpoint185
#print axioms TerminalHigh46Checkpoint185
theorem TerminalHigh46Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 46) via [1,1,1,1] = (word 935229895 288269536 1800602542 1609950518 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh46Checkpoint189
#print axioms TerminalHigh46Checkpoint189
theorem TerminalHigh46Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 46) via [1] = (word 1085177421 597572504 1801078867 2024099502 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh46Checkpoint192
#print axioms TerminalHigh46Checkpoint192
theorem TerminalHigh46 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 46) via [] = (word 1350157241 1407401202 1446255717 1276525428 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh46
#print axioms TerminalHigh46
terminal_cell TerminalHigh46 cell_key "high;46"
end AspisRefine.PinnedArithmetic
