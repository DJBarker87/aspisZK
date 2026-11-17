import AspisPinnedTerminalHigh36
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh37Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 37) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 253091073 1020148489 848656199 2014315694 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh37Checkpoint182
#print axioms TerminalHigh37Checkpoint182
theorem TerminalHigh37Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 37) via [1,1,1,1,1,1,1,1,1] = (word 891293782 1473172371 2037567104 1324218370 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh37Checkpoint185
#print axioms TerminalHigh37Checkpoint185
theorem TerminalHigh37Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 37) via [1,1,1,1,1,1] = (word 1266637062 1766552368 1158708896 176442886 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh37Checkpoint188
#print axioms TerminalHigh37Checkpoint188
theorem TerminalHigh37Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 37) via [1,1,1] = (word 514518704 1205006894 1212294329 1921878764 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh37Checkpoint191
#print axioms TerminalHigh37Checkpoint191
theorem TerminalHigh37 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 37) via [] = (word 1871852264 181799164 1059046301 1153943627 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh37
#print axioms TerminalHigh37
terminal_cell TerminalHigh37 cell_key "high;37"
end AspisRefine.PinnedArithmetic
