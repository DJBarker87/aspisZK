import AspisPinnedTerminalHigh54
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh55Checkpoint180 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 55) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1747088415 1257730939 1601292261 435219072 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh55Checkpoint180
#print axioms TerminalHigh55Checkpoint180
theorem TerminalHigh55Checkpoint184 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 55) via [1,1,1,1,1,1,1,1] = (word 436512923 325245097 2090161470 930627553 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh55Checkpoint184
#print axioms TerminalHigh55Checkpoint184
theorem TerminalHigh55Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 55) via [1,1,1,1] = (word 828761590 257232271 192668931 1311629854 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh55Checkpoint188
#print axioms TerminalHigh55Checkpoint188
theorem TerminalHigh55 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 55) via [] = (word 378991677 1271837140 1848842057 104136224 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh55
#print axioms TerminalHigh55
terminal_cell TerminalHigh55 cell_key "high;55"
end AspisRefine.PinnedArithmetic
