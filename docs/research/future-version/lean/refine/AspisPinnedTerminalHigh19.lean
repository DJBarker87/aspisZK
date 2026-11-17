import AspisPinnedTerminalHigh18
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh19Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 19) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 2043978391 587988322 11044662 329202972 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh19Checkpoint182
#print axioms TerminalHigh19Checkpoint182
theorem TerminalHigh19Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 19) via [1,1,1,1,1,1,1,1,1] = (word 1020597635 510701383 1195022642 1139904673 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh19Checkpoint185
#print axioms TerminalHigh19Checkpoint185
theorem TerminalHigh19Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 19) via [1,1,1,1,1,1] = (word 1452291803 54947491 1160175002 1134820440 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh19Checkpoint188
#print axioms TerminalHigh19Checkpoint188
theorem TerminalHigh19Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 19) via [1,1,1] = (word 1679622398 1151423897 565903717 968561715 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh19Checkpoint191
#print axioms TerminalHigh19Checkpoint191
theorem TerminalHigh19 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 19) via [] = (word 660866957 1848380238 61879924 1461944417 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh19
#print axioms TerminalHigh19
terminal_cell TerminalHigh19 cell_key "high;19"
end AspisRefine.PinnedArithmetic
