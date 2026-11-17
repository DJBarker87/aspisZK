import AspisPinnedTerminalHigh08
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh09Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 9) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1485622176 1785547716 1512786759 144465587 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh09Checkpoint182
#print axioms TerminalHigh09Checkpoint182
theorem TerminalHigh09Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 9) via [1,1,1,1,1,1,1,1,1,1] = (word 641381078 776917567 225430233 1973101406 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh09Checkpoint185
#print axioms TerminalHigh09Checkpoint185
theorem TerminalHigh09Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 9) via [1,1,1,1,1,1,1] = (word 1972528777 380079460 311385635 1311074113 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh09Checkpoint188
#print axioms TerminalHigh09Checkpoint188
theorem TerminalHigh09Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 9) via [1,1,1,1] = (word 1228622637 10422769 384342669 1410571154 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh09Checkpoint191
#print axioms TerminalHigh09Checkpoint191
theorem TerminalHigh09Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 9) via [1] = (word 2040654851 662623858 599636648 1984885009 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh09Checkpoint194
#print axioms TerminalHigh09Checkpoint194
theorem TerminalHigh09 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 9) via [] = (word 1698295063 859709599 1185827840 694044566 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh09
#print axioms TerminalHigh09
terminal_cell TerminalHigh09 cell_key "high;9"
end AspisRefine.PinnedArithmetic
