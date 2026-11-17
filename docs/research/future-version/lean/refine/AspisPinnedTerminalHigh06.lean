import AspisPinnedTerminalHigh05
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh06Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 6) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1627457647 162809037 1803607124 489594024 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh06Checkpoint182
#print axioms TerminalHigh06Checkpoint182
theorem TerminalHigh06Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 6) via [1,1,1,1,1,1,1,1,1,1] = (word 664382403 1268894442 2024011854 311398500 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh06Checkpoint185
#print axioms TerminalHigh06Checkpoint185
theorem TerminalHigh06Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 6) via [1,1,1,1,1,1,1] = (word 515884327 1079347266 681405291 1102801746 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh06Checkpoint188
#print axioms TerminalHigh06Checkpoint188
theorem TerminalHigh06Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 6) via [1,1,1,1] = (word 143219714 798271731 2066515768 1759505004 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh06Checkpoint191
#print axioms TerminalHigh06Checkpoint191
theorem TerminalHigh06Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 6) via [1] = (word 1147888694 1616656810 921835898 1765332530 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh06Checkpoint194
#print axioms TerminalHigh06Checkpoint194
theorem TerminalHigh06 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 6) via [] = (word 1747626041 983527768 1459385468 669303527 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh06
#print axioms TerminalHigh06
terminal_cell TerminalHigh06 cell_key "high;6"
end AspisRefine.PinnedArithmetic
