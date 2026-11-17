import AspisPinnedTerminalHigh09
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh10Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 10) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 2135693457 175660970 1548468129 1087071861 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh10Checkpoint182
#print axioms TerminalHigh10Checkpoint182
theorem TerminalHigh10Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 10) via [1,1,1,1,1,1,1,1,1,1] = (word 1206877977 1338439419 929277298 1682676916 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh10Checkpoint185
#print axioms TerminalHigh10Checkpoint185
theorem TerminalHigh10Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 10) via [1,1,1,1,1,1,1] = (word 1475978115 1590950475 601896972 1920328020 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh10Checkpoint188
#print axioms TerminalHigh10Checkpoint188
theorem TerminalHigh10Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 10) via [1,1,1,1] = (word 2074660380 1025587141 524795502 1567588713 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh10Checkpoint191
#print axioms TerminalHigh10Checkpoint191
theorem TerminalHigh10Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 10) via [1] = (word 625408464 1402037088 1395496368 32858179 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh10Checkpoint194
#print axioms TerminalHigh10Checkpoint194
theorem TerminalHigh10 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 10) via [] = (word 730487693 1664452858 1029377848 1976567406 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh10
#print axioms TerminalHigh10
terminal_cell TerminalHigh10 cell_key "high;10"
end AspisRefine.PinnedArithmetic
