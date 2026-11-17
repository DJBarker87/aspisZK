import AspisPinnedTerminalHigh60
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh61Checkpoint180 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 61) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 899352996 866690413 1292461296 1063871020 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh61Checkpoint180
#print axioms TerminalHigh61Checkpoint180
theorem TerminalHigh61Checkpoint184 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 61) via [1,1,1,1,1,1,1,1] = (word 476797314 811515800 1653102960 1246664122 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh61Checkpoint184
#print axioms TerminalHigh61Checkpoint184
theorem TerminalHigh61Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 61) via [1,1,1,1] = (word 1296115856 1958470221 1859196241 1489130438 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh61Checkpoint188
#print axioms TerminalHigh61Checkpoint188
theorem TerminalHigh61 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 61) via [] = (word 965298948 1605065381 1432254538 1067995234 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh61
#print axioms TerminalHigh61
terminal_cell TerminalHigh61 cell_key "high;61"
end AspisRefine.PinnedArithmetic
