import AspisPinnedTerminalHigh10
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh11Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 11) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 985210641 838218329 1182498167 1603472175 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh11Checkpoint182
#print axioms TerminalHigh11Checkpoint182
theorem TerminalHigh11Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 11) via [1,1,1,1,1,1,1,1,1] = (word 111711838 54624932 1419917447 304171986 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh11Checkpoint185
#print axioms TerminalHigh11Checkpoint185
theorem TerminalHigh11Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 11) via [1,1,1,1,1,1] = (word 1262713866 2063944959 542197344 603401623 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh11Checkpoint188
#print axioms TerminalHigh11Checkpoint188
theorem TerminalHigh11Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 11) via [1,1,1] = (word 1592434613 1523493839 1608126936 20151491 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh11Checkpoint191
#print axioms TerminalHigh11Checkpoint191
theorem TerminalHigh11 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 11) via [] = (word 795872601 2040957835 1404107719 1883517560 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh11
#print axioms TerminalHigh11
terminal_cell TerminalHigh11 cell_key "high;11"
end AspisRefine.PinnedArithmetic
