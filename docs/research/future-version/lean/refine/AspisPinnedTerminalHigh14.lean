import AspisPinnedTerminalHigh13
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh14Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 14) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1101799806 371396086 862006196 170647552 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh14Checkpoint182
#print axioms TerminalHigh14Checkpoint182
theorem TerminalHigh14Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 14) via [1,1,1,1,1,1,1,1,1] = (word 1387742343 1768185034 172365565 2065189886 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh14Checkpoint185
#print axioms TerminalHigh14Checkpoint185
theorem TerminalHigh14Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 14) via [1,1,1,1,1,1] = (word 152084424 1295171636 659288489 899003827 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh14Checkpoint188
#print axioms TerminalHigh14Checkpoint188
theorem TerminalHigh14Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 14) via [1,1,1] = (word 482785791 1192488173 2029917587 2025124611 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh14Checkpoint191
#print axioms TerminalHigh14Checkpoint191
theorem TerminalHigh14 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 14) via [] = (word 311059423 1652571533 1733427680 2085700016 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh14
#print axioms TerminalHigh14
terminal_cell TerminalHigh14 cell_key "high;14"
end AspisRefine.PinnedArithmetic
