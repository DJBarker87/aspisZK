import AspisPinnedTerminalPreflightCells
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh00Checkpoint184 : terminal_subterm% (R0P.g2High terminalSelector 0) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1170065011 1231667314 1583099581 1863386515 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh00Checkpoint184
#print axioms TerminalHigh00Checkpoint184
theorem TerminalHigh00Checkpoint187 : terminal_subterm% (R0P.g2High terminalSelector 0) via [1,1,1,1,1,1,1,1,1,1] = (word 1149266987 630599723 170508296 617044224 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh00Checkpoint187
#print axioms TerminalHigh00Checkpoint187
theorem TerminalHigh00Checkpoint190 : terminal_subterm% (R0P.g2High terminalSelector 0) via [1,1,1,1,1,1,1] = (word 881908708 1877975108 1789686448 359548514 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh00Checkpoint190
#print axioms TerminalHigh00Checkpoint190
theorem TerminalHigh00Checkpoint193 : terminal_subterm% (R0P.g2High terminalSelector 0) via [1,1,1,1] = (word 244968377 631852269 970978484 1462461453 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh00Checkpoint193
#print axioms TerminalHigh00Checkpoint193
theorem TerminalHigh00Checkpoint196 : terminal_subterm% (R0P.g2High terminalSelector 0) via [1] = (word 822241274 1582897819 1117915929 140652650 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh00Checkpoint196
#print axioms TerminalHigh00Checkpoint196
theorem TerminalHigh00 : terminal_subterm% (R0P.g2High terminalSelector 0) via [] = (word 823067763 1371351025 236017064 1221660692 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh00
#print axioms TerminalHigh00
terminal_cell TerminalHigh00 cell_key "high;0"
end AspisRefine.PinnedArithmetic
