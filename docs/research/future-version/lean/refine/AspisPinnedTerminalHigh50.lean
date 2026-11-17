import AspisPinnedTerminalHigh49
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh50Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 50) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1935994883 743263936 1002794271 1450596221 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh50Checkpoint182
#print axioms TerminalHigh50Checkpoint182
theorem TerminalHigh50Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 50) via [1,1,1,1,1,1,1,1,1] = (word 1924474430 1255677884 137736648 698136457 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh50Checkpoint185
#print axioms TerminalHigh50Checkpoint185
theorem TerminalHigh50Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 50) via [1,1,1,1,1,1] = (word 1717535228 1363869971 1789972747 1951280864 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh50Checkpoint188
#print axioms TerminalHigh50Checkpoint188
theorem TerminalHigh50Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 50) via [1,1,1] = (word 1734369928 460885942 485104278 1378285153 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh50Checkpoint191
#print axioms TerminalHigh50Checkpoint191
theorem TerminalHigh50 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 50) via [] = (word 246235546 1827975513 786378788 1628239082 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh50
#print axioms TerminalHigh50
terminal_cell TerminalHigh50 cell_key "high;50"
end AspisRefine.PinnedArithmetic
