import AspisPinnedTerminalHigh53
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh54Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 54) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1546120695 587042800 1301422500 556471497 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh54Checkpoint181
#print axioms TerminalHigh54Checkpoint181
theorem TerminalHigh54Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 54) via [1,1,1,1,1,1,1,1] = (word 728073383 2070103086 232615170 1909529725 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh54Checkpoint185
#print axioms TerminalHigh54Checkpoint185
theorem TerminalHigh54Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 54) via [1,1,1,1] = (word 919372423 1685166234 1143949642 96748137 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh54Checkpoint189
#print axioms TerminalHigh54Checkpoint189
theorem TerminalHigh54Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 54) via [1] = (word 375354897 1078321110 1200756944 173016870 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh54Checkpoint192
#print axioms TerminalHigh54Checkpoint192
theorem TerminalHigh54 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 54) via [] = (word 51867533 1054417620 1836598908 466791634 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh54
#print axioms TerminalHigh54
terminal_cell TerminalHigh54 cell_key "high;54"
end AspisRefine.PinnedArithmetic
