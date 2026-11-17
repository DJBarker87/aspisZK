import AspisPinnedTerminalHigh04
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh05Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 5) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1002619849 1258009596 24409716 1529848900 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh05Checkpoint182
#print axioms TerminalHigh05Checkpoint182
theorem TerminalHigh05Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 5) via [1,1,1,1,1,1,1,1,1,1] = (word 1448470819 552158870 1572013335 970121817 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh05Checkpoint185
#print axioms TerminalHigh05Checkpoint185
theorem TerminalHigh05Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 5) via [1,1,1,1,1,1,1] = (word 1477556823 1829280311 587169915 1592769053 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh05Checkpoint188
#print axioms TerminalHigh05Checkpoint188
theorem TerminalHigh05Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 5) via [1,1,1,1] = (word 865396093 359980921 1083186451 2057983192 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh05Checkpoint191
#print axioms TerminalHigh05Checkpoint191
theorem TerminalHigh05Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 5) via [1] = (word 624401723 891591595 983598544 1511647664 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh05Checkpoint194
#print axioms TerminalHigh05Checkpoint194
theorem TerminalHigh05 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 5) via [] = (word 1761565095 2080654164 1368322456 940507086 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh05
#print axioms TerminalHigh05
terminal_cell TerminalHigh05 cell_key "high;5"
end AspisRefine.PinnedArithmetic
