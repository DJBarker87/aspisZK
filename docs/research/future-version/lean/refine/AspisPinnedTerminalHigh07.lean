import AspisPinnedTerminalHigh06
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh07Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 7) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1815232722 763365239 728645964 1606662869 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh07Checkpoint182
#print axioms TerminalHigh07Checkpoint182
theorem TerminalHigh07Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 7) via [1,1,1,1,1,1,1,1,1] = (word 1446899174 1262724322 154702833 1003376023 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh07Checkpoint185
#print axioms TerminalHigh07Checkpoint185
theorem TerminalHigh07Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 7) via [1,1,1,1,1,1] = (word 1186021259 1012268361 100322538 726201729 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh07Checkpoint188
#print axioms TerminalHigh07Checkpoint188
theorem TerminalHigh07Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 7) via [1,1,1] = (word 1926369417 1792674861 1743286106 1799731380 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh07Checkpoint191
#print axioms TerminalHigh07Checkpoint191
theorem TerminalHigh07 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 7) via [] = (word 1368457288 1028650972 1273802571 1936260359 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh07
#print axioms TerminalHigh07
terminal_cell TerminalHigh07 cell_key "high;7"
end AspisRefine.PinnedArithmetic
