import AspisPinnedTerminalHigh23
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh24Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 24) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 8969157 2006012693 520421973 1181173017 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh24Checkpoint182
#print axioms TerminalHigh24Checkpoint182
theorem TerminalHigh24Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 24) via [1,1,1,1,1,1,1,1,1,1] = (word 1679079900 2038199449 50200404 1933107078 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh24Checkpoint185
#print axioms TerminalHigh24Checkpoint185
theorem TerminalHigh24Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 24) via [1,1,1,1,1,1,1] = (word 993198618 1955203224 1503426926 883468415 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh24Checkpoint188
#print axioms TerminalHigh24Checkpoint188
theorem TerminalHigh24Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 24) via [1,1,1,1] = (word 343669844 739369227 1201384588 968541115 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh24Checkpoint191
#print axioms TerminalHigh24Checkpoint191
theorem TerminalHigh24Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 24) via [1] = (word 1446993629 139697043 99060640 1372852179 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh24Checkpoint194
#print axioms TerminalHigh24Checkpoint194
theorem TerminalHigh24 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 24) via [] = (word 1050721117 184817898 63114724 195002370 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh24
#print axioms TerminalHigh24
terminal_cell TerminalHigh24 cell_key "high;24"
end AspisRefine.PinnedArithmetic
