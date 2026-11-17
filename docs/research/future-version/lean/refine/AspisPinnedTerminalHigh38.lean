import AspisPinnedTerminalHigh37
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh38Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 38) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 465872451 1754852066 1865912114 1794078991 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh38Checkpoint182
#print axioms TerminalHigh38Checkpoint182
theorem TerminalHigh38Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 38) via [1,1,1,1,1,1,1,1,1] = (word 423402818 1856672119 1066561010 1955100838 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh38Checkpoint185
#print axioms TerminalHigh38Checkpoint185
theorem TerminalHigh38Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 38) via [1,1,1,1,1,1] = (word 1906124067 645285965 2032603726 903376727 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh38Checkpoint188
#print axioms TerminalHigh38Checkpoint188
theorem TerminalHigh38Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 38) via [1,1,1] = (word 787330194 1313945718 949928018 2070779730 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh38Checkpoint191
#print axioms TerminalHigh38Checkpoint191
theorem TerminalHigh38 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 38) via [] = (word 1064517851 1355488244 1768820563 2010242493 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh38
#print axioms TerminalHigh38
terminal_cell TerminalHigh38 cell_key "high;38"
end AspisRefine.PinnedArithmetic
