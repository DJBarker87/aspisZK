import AspisPinnedTerminalHigh26
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh27Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 27) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1590819762 1315006004 1365904489 265360302 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh27Checkpoint181
#print axioms TerminalHigh27Checkpoint181
theorem TerminalHigh27Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 27) via [1,1,1,1,1,1,1,1] = (word 1786315683 1898100541 2073040972 915170631 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh27Checkpoint185
#print axioms TerminalHigh27Checkpoint185
theorem TerminalHigh27Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 27) via [1,1,1,1] = (word 1108411116 636390770 376758529 1041362311 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh27Checkpoint189
#print axioms TerminalHigh27Checkpoint189
theorem TerminalHigh27Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 27) via [1] = (word 516878422 828157335 906656921 1986741728 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh27Checkpoint192
#print axioms TerminalHigh27Checkpoint192
theorem TerminalHigh27 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 27) via [] = (word 460541631 1461836906 580786564 1791846321 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh27
#print axioms TerminalHigh27
terminal_cell TerminalHigh27 cell_key "high;27"
end AspisRefine.PinnedArithmetic
