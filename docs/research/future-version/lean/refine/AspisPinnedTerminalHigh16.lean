import AspisPinnedTerminalHigh15
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh16Checkpoint183 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 16) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1179762401 1271699309 199566370 966683147 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh16Checkpoint183
#print axioms TerminalHigh16Checkpoint183
theorem TerminalHigh16Checkpoint186 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 16) via [1,1,1,1,1,1,1,1,1,1] = (word 536023798 1469150713 620746053 1627798941 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh16Checkpoint186
#print axioms TerminalHigh16Checkpoint186
theorem TerminalHigh16Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 16) via [1,1,1,1,1,1,1] = (word 663690567 1692702357 1908194104 871619443 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh16Checkpoint189
#print axioms TerminalHigh16Checkpoint189
theorem TerminalHigh16Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 16) via [1,1,1,1] = (word 1136627870 1980958696 979417490 528634013 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh16Checkpoint192
#print axioms TerminalHigh16Checkpoint192
theorem TerminalHigh16Checkpoint195 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 16) via [1] = (word 919366753 1831318519 1134095205 1410881015 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh16Checkpoint195
#print axioms TerminalHigh16Checkpoint195
theorem TerminalHigh16 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 16) via [] = (word 1561944371 1293991544 1350720713 26547861 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh16
#print axioms TerminalHigh16
terminal_cell TerminalHigh16 cell_key "high;16"
end AspisRefine.PinnedArithmetic
