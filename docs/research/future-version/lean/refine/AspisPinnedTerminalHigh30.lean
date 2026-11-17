import AspisPinnedTerminalHigh29
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh30Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 30) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1027532215 1607784303 2083139270 1692649796 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh30Checkpoint181
#print axioms TerminalHigh30Checkpoint181
theorem TerminalHigh30Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 30) via [1,1,1,1,1,1,1,1] = (word 292788556 694111029 1893551400 886284497 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh30Checkpoint185
#print axioms TerminalHigh30Checkpoint185
theorem TerminalHigh30Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 30) via [1,1,1,1] = (word 258686082 1386522600 1514544507 778559310 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh30Checkpoint189
#print axioms TerminalHigh30Checkpoint189
theorem TerminalHigh30Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 30) via [1] = (word 1207854574 2120972026 1023064599 664466318 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh30Checkpoint192
#print axioms TerminalHigh30Checkpoint192
theorem TerminalHigh30 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 30) via [] = (word 1841478514 883092514 1868506725 1854578675 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh30
#print axioms TerminalHigh30
terminal_cell TerminalHigh30 cell_key "high;30"
end AspisRefine.PinnedArithmetic
