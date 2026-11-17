import AspisPinnedTerminalHigh32
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh33Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 33) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 600999031 648873971 2123445537 1299073482 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh33Checkpoint182
#print axioms TerminalHigh33Checkpoint182
theorem TerminalHigh33Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 33) via [1,1,1,1,1,1,1,1,1,1] = (word 948482548 2084098619 1674139773 592771715 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh33Checkpoint185
#print axioms TerminalHigh33Checkpoint185
theorem TerminalHigh33Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 33) via [1,1,1,1,1,1,1] = (word 169046958 758850154 682390603 363235262 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh33Checkpoint188
#print axioms TerminalHigh33Checkpoint188
theorem TerminalHigh33Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 33) via [1,1,1,1] = (word 1847486215 1044259320 1106772155 1620079302 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh33Checkpoint191
#print axioms TerminalHigh33Checkpoint191
theorem TerminalHigh33Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 33) via [1] = (word 638679989 505963368 1000882905 1718480827 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh33Checkpoint194
#print axioms TerminalHigh33Checkpoint194
theorem TerminalHigh33 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 33) via [] = (word 1574224003 137823931 117809012 201187114 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh33
#print axioms TerminalHigh33
terminal_cell TerminalHigh33 cell_key "high;33"
end AspisRefine.PinnedArithmetic
