import AspisPinnedTerminalHigh35
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh36Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 36) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 623201563 717355482 1439463260 444007404 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh36Checkpoint182
#print axioms TerminalHigh36Checkpoint182
theorem TerminalHigh36Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 36) via [1,1,1,1,1,1,1,1,1,1] = (word 1013753899 1513772264 551818895 342302664 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh36Checkpoint185
#print axioms TerminalHigh36Checkpoint185
theorem TerminalHigh36Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 36) via [1,1,1,1,1,1,1] = (word 1894781397 1948538477 364357773 77752974 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh36Checkpoint188
#print axioms TerminalHigh36Checkpoint188
theorem TerminalHigh36Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 36) via [1,1,1,1] = (word 674599813 698488950 950276802 1122813176 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh36Checkpoint191
#print axioms TerminalHigh36Checkpoint191
theorem TerminalHigh36Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 36) via [1] = (word 1724895693 756511217 756159690 767626289 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh36Checkpoint194
#print axioms TerminalHigh36Checkpoint194
theorem TerminalHigh36 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 36) via [] = (word 89374968 167349830 1817712200 1110842765 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh36
#print axioms TerminalHigh36
terminal_cell TerminalHigh36 cell_key "high;36"
end AspisRefine.PinnedArithmetic
