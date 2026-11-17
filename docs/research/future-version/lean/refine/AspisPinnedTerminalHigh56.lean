import AspisPinnedTerminalHigh55
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh56Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 56) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 562770222 1138194442 631598995 1870903124 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh56Checkpoint182
#print axioms TerminalHigh56Checkpoint182
theorem TerminalHigh56Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 56) via [1,1,1,1,1,1,1,1,1] = (word 273619412 629459827 412113146 1957382388 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh56Checkpoint185
#print axioms TerminalHigh56Checkpoint185
theorem TerminalHigh56Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 56) via [1,1,1,1,1,1] = (word 2139742677 360088712 1053722931 1862750406 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh56Checkpoint188
#print axioms TerminalHigh56Checkpoint188
theorem TerminalHigh56Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 56) via [1,1,1] = (word 90014385 689750597 259984455 1338226464 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh56Checkpoint191
#print axioms TerminalHigh56Checkpoint191
theorem TerminalHigh56 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 56) via [] = (word 1927767593 308190410 742435092 289296572 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh56
#print axioms TerminalHigh56
terminal_cell TerminalHigh56 cell_key "high;56"
end AspisRefine.PinnedArithmetic
