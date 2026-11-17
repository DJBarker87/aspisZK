import AspisPinnedTerminalHigh11
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh12Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 12) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 2107102525 1338888387 1325365901 876568185 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh12Checkpoint182
#print axioms TerminalHigh12Checkpoint182
theorem TerminalHigh12Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 12) via [1,1,1,1,1,1,1,1,1,1] = (word 1643051054 203274208 265217134 1615801125 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh12Checkpoint185
#print axioms TerminalHigh12Checkpoint185
theorem TerminalHigh12Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 12) via [1,1,1,1,1,1,1] = (word 1423307976 1977845463 2090558214 1255071990 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh12Checkpoint188
#print axioms TerminalHigh12Checkpoint188
theorem TerminalHigh12Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 12) via [1,1,1,1] = (word 118297632 40384924 1108886451 144941109 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh12Checkpoint191
#print axioms TerminalHigh12Checkpoint191
theorem TerminalHigh12Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 12) via [1] = (word 1832093177 1966064688 2040596645 1945784622 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh12Checkpoint194
#print axioms TerminalHigh12Checkpoint194
theorem TerminalHigh12 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 12) via [] = (word 1375860156 1254723647 371468336 991673597 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh12
#print axioms TerminalHigh12
terminal_cell TerminalHigh12 cell_key "high;12"
end AspisRefine.PinnedArithmetic
