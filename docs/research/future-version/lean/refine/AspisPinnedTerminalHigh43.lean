import AspisPinnedTerminalHigh42
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh43Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 43) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1403865384 1186000047 2049822220 562388209 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh43Checkpoint181
#print axioms TerminalHigh43Checkpoint181
theorem TerminalHigh43Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 43) via [1,1,1,1,1,1,1,1] = (word 1473427753 1619122209 349222541 1436932603 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh43Checkpoint185
#print axioms TerminalHigh43Checkpoint185
theorem TerminalHigh43Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 43) via [1,1,1,1] = (word 233981468 587330110 52812766 1715431873 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh43Checkpoint189
#print axioms TerminalHigh43Checkpoint189
theorem TerminalHigh43Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 43) via [1] = (word 1721494842 508396284 374147201 953280646 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh43Checkpoint192
#print axioms TerminalHigh43Checkpoint192
theorem TerminalHigh43 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 43) via [] = (word 628700181 1243360258 722773647 370425346 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh43
#print axioms TerminalHigh43
terminal_cell TerminalHigh43 cell_key "high;43"
end AspisRefine.PinnedArithmetic
