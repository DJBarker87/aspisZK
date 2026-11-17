import AspisPinnedTerminalHigh28
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh29Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 29) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1724739248 656956230 1386177270 1521531367 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh29Checkpoint181
#print axioms TerminalHigh29Checkpoint181
theorem TerminalHigh29Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 29) via [1,1,1,1,1,1,1,1] = (word 37164704 1518942489 1959626233 536930958 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh29Checkpoint185
#print axioms TerminalHigh29Checkpoint185
theorem TerminalHigh29Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 29) via [1,1,1,1] = (word 587202803 1202893752 930201884 1999102030 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh29Checkpoint189
#print axioms TerminalHigh29Checkpoint189
theorem TerminalHigh29Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 29) via [1] = (word 1221968506 1201393006 1689986094 1506765984 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh29Checkpoint192
#print axioms TerminalHigh29Checkpoint192
theorem TerminalHigh29 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 29) via [] = (word 1495736551 1689198448 268865095 54156142 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh29
#print axioms TerminalHigh29
terminal_cell TerminalHigh29 cell_key "high;29"
end AspisRefine.PinnedArithmetic
