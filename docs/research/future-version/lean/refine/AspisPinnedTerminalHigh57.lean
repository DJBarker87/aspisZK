import AspisPinnedTerminalHigh56
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh57Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 57) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 2059557672 1501775216 147816291 770962459 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh57Checkpoint181
#print axioms TerminalHigh57Checkpoint181
theorem TerminalHigh57Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 57) via [1,1,1,1,1,1,1,1] = (word 2000694868 1877230070 481260154 1339274437 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh57Checkpoint185
#print axioms TerminalHigh57Checkpoint185
theorem TerminalHigh57Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 57) via [1,1,1,1] = (word 2108140766 105285625 831922798 2037030893 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh57Checkpoint189
#print axioms TerminalHigh57Checkpoint189
theorem TerminalHigh57Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 57) via [1] = (word 879359637 1476606780 413123837 231327080 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh57Checkpoint192
#print axioms TerminalHigh57Checkpoint192
theorem TerminalHigh57 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 57) via [] = (word 223414404 1586484530 1854225409 1423497564 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh57
#print axioms TerminalHigh57
terminal_cell TerminalHigh57 cell_key "high;57"
end AspisRefine.PinnedArithmetic
