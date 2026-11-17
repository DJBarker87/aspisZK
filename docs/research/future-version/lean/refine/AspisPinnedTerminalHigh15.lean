import AspisPinnedTerminalHigh14
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh15Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 15) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1855138976 467986232 1784295981 434485485 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh15Checkpoint181
#print axioms TerminalHigh15Checkpoint181
theorem TerminalHigh15Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 15) via [1,1,1,1,1,1,1,1] = (word 463431465 1315263585 1133190183 1766609375 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh15Checkpoint185
#print axioms TerminalHigh15Checkpoint185
theorem TerminalHigh15Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 15) via [1,1,1,1] = (word 1550548574 379849833 1607413287 538717305 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh15Checkpoint189
#print axioms TerminalHigh15Checkpoint189
theorem TerminalHigh15Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 15) via [1] = (word 692022162 1540602281 806263487 822631733 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh15Checkpoint192
#print axioms TerminalHigh15Checkpoint192
theorem TerminalHigh15 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 15) via [] = (word 621536478 728764917 1366828253 2090110303 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh15
#print axioms TerminalHigh15
terminal_cell TerminalHigh15 cell_key "high;15"
end AspisRefine.PinnedArithmetic
