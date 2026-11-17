import AspisPinnedTerminalHigh50
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh51Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 51) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 77900898 1275835093 433425953 1741598797 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh51Checkpoint181
#print axioms TerminalHigh51Checkpoint181
theorem TerminalHigh51Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 51) via [1,1,1,1,1,1,1,1] = (word 863152961 1235693739 524571186 1573239445 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh51Checkpoint185
#print axioms TerminalHigh51Checkpoint185
theorem TerminalHigh51Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 51) via [1,1,1,1] = (word 212633447 111632915 834720611 1674979418 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh51Checkpoint189
#print axioms TerminalHigh51Checkpoint189
theorem TerminalHigh51Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 51) via [1] = (word 318413604 187636152 906071199 836762432 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh51Checkpoint192
#print axioms TerminalHigh51Checkpoint192
theorem TerminalHigh51 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 51) via [] = (word 559886151 1697809762 1639336917 573026700 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh51
#print axioms TerminalHigh51
terminal_cell TerminalHigh51 cell_key "high;51"
end AspisRefine.PinnedArithmetic
