import AspisPinnedTerminalHigh03
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh04Checkpoint183 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 4) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 78978447 1050355855 1512964471 1786788203 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh04Checkpoint183
#print axioms TerminalHigh04Checkpoint183
theorem TerminalHigh04Checkpoint186 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 4) via [1,1,1,1,1,1,1,1,1,1] = (word 785534880 1820230462 1434504489 143285532 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh04Checkpoint186
#print axioms TerminalHigh04Checkpoint186
theorem TerminalHigh04Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 4) via [1,1,1,1,1,1,1] = (word 1549427728 492358107 1291905052 1307937152 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh04Checkpoint189
#print axioms TerminalHigh04Checkpoint189
theorem TerminalHigh04Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 4) via [1,1,1,1] = (word 2095183330 1241355436 1247823012 2043123410 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh04Checkpoint192
#print axioms TerminalHigh04Checkpoint192
theorem TerminalHigh04Checkpoint195 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 4) via [1] = (word 1287549620 1470205092 41817760 1067634111 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh04Checkpoint195
#print axioms TerminalHigh04Checkpoint195
theorem TerminalHigh04 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 4) via [] = (word 1139104067 443772907 170285444 1714355120 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh04
#print axioms TerminalHigh04
terminal_cell TerminalHigh04 cell_key "high;4"
end AspisRefine.PinnedArithmetic
