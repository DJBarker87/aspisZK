import AspisPinnedTerminalHigh61
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh62Checkpoint180 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 62) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 28859981 1318767900 802568300 204628499 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh62Checkpoint180
#print axioms TerminalHigh62Checkpoint180
theorem TerminalHigh62Checkpoint184 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 62) via [1,1,1,1,1,1,1,1] = (word 1456073504 113628482 1290619407 1135423672 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh62Checkpoint184
#print axioms TerminalHigh62Checkpoint184
theorem TerminalHigh62Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 62) via [1,1,1,1] = (word 1308877554 1404286666 17560764 1453553767 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh62Checkpoint188
#print axioms TerminalHigh62Checkpoint188
theorem TerminalHigh62 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 62) via [] = (word 1890354982 943271859 515507705 937576889 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh62
#print axioms TerminalHigh62
terminal_cell TerminalHigh62 cell_key "high;62"
end AspisRefine.PinnedArithmetic
