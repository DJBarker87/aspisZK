import AspisPinnedTerminalHigh01
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh02Checkpoint183 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 2) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1103057844 1544684702 821350501 545336981 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh02Checkpoint183
#print axioms TerminalHigh02Checkpoint183
theorem TerminalHigh02Checkpoint186 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 2) via [1,1,1,1,1,1,1,1,1,1] = (word 599166553 1959588847 1684135960 601503605 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh02Checkpoint186
#print axioms TerminalHigh02Checkpoint186
theorem TerminalHigh02Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 2) via [1,1,1,1,1,1,1] = (word 2089150159 1300452548 1518795304 1643045632 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh02Checkpoint189
#print axioms TerminalHigh02Checkpoint189
theorem TerminalHigh02Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 2) via [1,1,1,1] = (word 76816697 1011323775 616386735 794539791 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh02Checkpoint192
#print axioms TerminalHigh02Checkpoint192
theorem TerminalHigh02Checkpoint195 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 2) via [1] = (word 1032777055 285738183 1000269226 497297315 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh02Checkpoint195
#print axioms TerminalHigh02Checkpoint195
theorem TerminalHigh02 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 2) via [] = (word 1084400115 1610530758 1407504099 746671147 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh02
#print axioms TerminalHigh02
terminal_cell TerminalHigh02 cell_key "high;2"
end AspisRefine.PinnedArithmetic
