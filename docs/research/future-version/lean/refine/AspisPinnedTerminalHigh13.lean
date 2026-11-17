import AspisPinnedTerminalHigh12
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh13Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 13) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1704132664 262105263 684383463 656505447 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh13Checkpoint182
#print axioms TerminalHigh13Checkpoint182
theorem TerminalHigh13Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 13) via [1,1,1,1,1,1,1,1,1] = (word 835040581 1541908577 574620878 490943997 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh13Checkpoint185
#print axioms TerminalHigh13Checkpoint185
theorem TerminalHigh13Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 13) via [1,1,1,1,1,1] = (word 1697346786 1557685283 1935325211 1955141212 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh13Checkpoint188
#print axioms TerminalHigh13Checkpoint188
theorem TerminalHigh13Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 13) via [1,1,1] = (word 437830414 742238041 1172420654 118032041 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh13Checkpoint191
#print axioms TerminalHigh13Checkpoint191
theorem TerminalHigh13 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 13) via [] = (word 1254474331 1040762697 904223733 892106923 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh13
#print axioms TerminalHigh13
terminal_cell TerminalHigh13 cell_key "high;13"
end AspisRefine.PinnedArithmetic
