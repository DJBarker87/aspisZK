import AspisPinnedTerminalHigh33
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh34Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 34) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1887412405 1095064670 1255390171 2039954935 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh34Checkpoint182
#print axioms TerminalHigh34Checkpoint182
theorem TerminalHigh34Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 34) via [1,1,1,1,1,1,1,1,1,1] = (word 930276548 601671775 1589342767 116765493 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh34Checkpoint185
#print axioms TerminalHigh34Checkpoint185
theorem TerminalHigh34Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 34) via [1,1,1,1,1,1,1] = (word 439778420 219283317 1708145483 966996638 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh34Checkpoint188
#print axioms TerminalHigh34Checkpoint188
theorem TerminalHigh34Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 34) via [1,1,1,1] = (word 492163775 144821179 462658224 1121211323 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh34Checkpoint191
#print axioms TerminalHigh34Checkpoint191
theorem TerminalHigh34Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 34) via [1] = (word 442412545 1243269534 898903152 78563971 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh34Checkpoint194
#print axioms TerminalHigh34Checkpoint194
theorem TerminalHigh34 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 34) via [] = (word 1742208554 748233713 140933479 259090910 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh34
#print axioms TerminalHigh34
terminal_cell TerminalHigh34 cell_key "high;34"
end AspisRefine.PinnedArithmetic
