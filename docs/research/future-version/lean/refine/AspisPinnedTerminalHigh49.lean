import AspisPinnedTerminalHigh48
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh49Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 49) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1427482787 1556609016 10966023 26558058 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh49Checkpoint182
#print axioms TerminalHigh49Checkpoint182
theorem TerminalHigh49Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 49) via [1,1,1,1,1,1,1,1,1] = (word 166046201 1328329009 1332257828 112778339 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh49Checkpoint185
#print axioms TerminalHigh49Checkpoint185
theorem TerminalHigh49Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 49) via [1,1,1,1,1,1] = (word 760114660 1586343007 219779058 652279897 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh49Checkpoint188
#print axioms TerminalHigh49Checkpoint188
theorem TerminalHigh49Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 49) via [1,1,1] = (word 686939164 383298075 387529044 839236476 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh49Checkpoint191
#print axioms TerminalHigh49Checkpoint191
theorem TerminalHigh49 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 49) via [] = (word 2121387948 326175387 205282914 1689339599 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh49
#print axioms TerminalHigh49
terminal_cell TerminalHigh49 cell_key "high;49"
end AspisRefine.PinnedArithmetic
