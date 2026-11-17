import AspisPinnedTerminalHigh17
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh18Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 18) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 607736096 2010174182 1315911320 1928153554 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh18Checkpoint182
#print axioms TerminalHigh18Checkpoint182
theorem TerminalHigh18Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 18) via [1,1,1,1,1,1,1,1,1,1] = (word 137970768 1035729376 931207978 1102224403 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh18Checkpoint185
#print axioms TerminalHigh18Checkpoint185
theorem TerminalHigh18Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 18) via [1,1,1,1,1,1,1] = (word 1048361193 1542967421 1640044046 286547517 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh18Checkpoint188
#print axioms TerminalHigh18Checkpoint188
theorem TerminalHigh18Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 18) via [1,1,1,1] = (word 2134373147 566151751 1349514407 468883506 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh18Checkpoint191
#print axioms TerminalHigh18Checkpoint191
theorem TerminalHigh18Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 18) via [1] = (word 1287524508 1593575781 700785427 1192016191 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh18Checkpoint194
#print axioms TerminalHigh18Checkpoint194
theorem TerminalHigh18 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 18) via [] = (word 2030046443 1576429992 1951437930 505582940 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh18
#print axioms TerminalHigh18
terminal_cell TerminalHigh18 cell_key "high;18"
end AspisRefine.PinnedArithmetic
