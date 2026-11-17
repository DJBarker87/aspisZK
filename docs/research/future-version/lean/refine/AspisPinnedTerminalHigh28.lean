import AspisPinnedTerminalHigh27
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh28Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 28) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 226035624 1190841739 391669133 772546616 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh28Checkpoint182
#print axioms TerminalHigh28Checkpoint182
theorem TerminalHigh28Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 28) via [1,1,1,1,1,1,1,1,1] = (word 1721838 992569935 2021302717 2033756321 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh28Checkpoint185
#print axioms TerminalHigh28Checkpoint185
theorem TerminalHigh28Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 28) via [1,1,1,1,1,1] = (word 1245913140 1811131541 1446235839 87206857 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh28Checkpoint188
#print axioms TerminalHigh28Checkpoint188
theorem TerminalHigh28Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 28) via [1,1,1] = (word 841370645 1966124244 452391148 1534273837 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh28Checkpoint191
#print axioms TerminalHigh28Checkpoint191
theorem TerminalHigh28 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 28) via [] = (word 551268269 1303808469 1201729209 4647060 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh28
#print axioms TerminalHigh28
terminal_cell TerminalHigh28 cell_key "high;28"
end AspisRefine.PinnedArithmetic
