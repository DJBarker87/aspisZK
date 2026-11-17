import AspisPinnedTerminalHigh38
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh39Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 39) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1879685921 303933236 1488750839 72755323 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh39Checkpoint181
#print axioms TerminalHigh39Checkpoint181
theorem TerminalHigh39Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 39) via [1,1,1,1,1,1,1,1] = (word 307079707 731486408 1101285131 816576020 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh39Checkpoint185
#print axioms TerminalHigh39Checkpoint185
theorem TerminalHigh39Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 39) via [1,1,1,1] = (word 1236211631 981058591 787272297 1241284842 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh39Checkpoint189
#print axioms TerminalHigh39Checkpoint189
theorem TerminalHigh39Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 39) via [1] = (word 416745643 194204359 859742621 1528052744 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh39Checkpoint192
#print axioms TerminalHigh39Checkpoint192
theorem TerminalHigh39 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 39) via [] = (word 915156081 1656111257 45611540 2126769769 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh39
#print axioms TerminalHigh39
terminal_cell TerminalHigh39 cell_key "high;39"
end AspisRefine.PinnedArithmetic
