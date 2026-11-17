import AspisPinnedTerminalHigh19
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh20Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 20) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1850723995 2131769630 1171019695 1662374232 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh20Checkpoint182
#print axioms TerminalHigh20Checkpoint182
theorem TerminalHigh20Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 20) via [1,1,1,1,1,1,1,1,1,1] = (word 1656747604 2131641389 1035439564 1415917520 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh20Checkpoint185
#print axioms TerminalHigh20Checkpoint185
theorem TerminalHigh20Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 20) via [1,1,1,1,1,1,1] = (word 85757077 898958402 1386269868 1803885118 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh20Checkpoint188
#print axioms TerminalHigh20Checkpoint188
theorem TerminalHigh20Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 20) via [1,1,1,1] = (word 168575157 1314381068 148140068 453818919 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh20Checkpoint191
#print axioms TerminalHigh20Checkpoint191
theorem TerminalHigh20Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 20) via [1] = (word 1396737296 1211283186 1501693288 1031237325 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh20Checkpoint194
#print axioms TerminalHigh20Checkpoint194
theorem TerminalHigh20 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 20) via [] = (word 1131740836 1802368028 1791785650 609553728 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh20
#print axioms TerminalHigh20
terminal_cell TerminalHigh20 cell_key "high;20"
end AspisRefine.PinnedArithmetic
