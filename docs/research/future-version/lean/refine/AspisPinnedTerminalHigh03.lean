import AspisPinnedTerminalHigh02
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh03Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 3) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1319387425 696229652 184187603 1056964990 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh03Checkpoint182
#print axioms TerminalHigh03Checkpoint182
theorem TerminalHigh03Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 3) via [1,1,1,1,1,1,1,1,1,1] = (word 124153208 950042284 219124381 2146364503 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh03Checkpoint185
#print axioms TerminalHigh03Checkpoint185
theorem TerminalHigh03Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 3) via [1,1,1,1,1,1,1] = (word 1563939633 1480896591 1364493172 1230198643 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh03Checkpoint188
#print axioms TerminalHigh03Checkpoint188
theorem TerminalHigh03Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 3) via [1,1,1,1] = (word 2004887104 997220242 34544830 1007075031 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh03Checkpoint191
#print axioms TerminalHigh03Checkpoint191
theorem TerminalHigh03Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 3) via [1] = (word 1364208041 1708676743 1319554819 846866872 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh03Checkpoint194
#print axioms TerminalHigh03Checkpoint194
theorem TerminalHigh03 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 3) via [] = (word 270362422 1864948690 2122686852 1916049139 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh03
#print axioms TerminalHigh03
terminal_cell TerminalHigh03 cell_key "high;3"
end AspisRefine.PinnedArithmetic
