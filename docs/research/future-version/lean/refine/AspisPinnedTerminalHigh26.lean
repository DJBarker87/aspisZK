import AspisPinnedTerminalHigh25
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh26Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 26) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 383296685 1280906108 76154550 259853862 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh26Checkpoint182
#print axioms TerminalHigh26Checkpoint182
theorem TerminalHigh26Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 26) via [1,1,1,1,1,1,1,1,1] = (word 621415983 856478458 2145197684 2140766392 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh26Checkpoint185
#print axioms TerminalHigh26Checkpoint185
theorem TerminalHigh26Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 26) via [1,1,1,1,1,1] = (word 24496075 1900888399 1665468944 1391833136 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh26Checkpoint188
#print axioms TerminalHigh26Checkpoint188
theorem TerminalHigh26Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 26) via [1,1,1] = (word 789933639 38782391 1230790444 603365345 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh26Checkpoint191
#print axioms TerminalHigh26Checkpoint191
theorem TerminalHigh26 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 26) via [] = (word 710491420 1445383908 897326678 1087826674 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh26
#print axioms TerminalHigh26
terminal_cell TerminalHigh26 cell_key "high;26"
end AspisRefine.PinnedArithmetic
