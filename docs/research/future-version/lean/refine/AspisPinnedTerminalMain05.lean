import AspisPinnedTerminalMain04
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain05Checkpoint102 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 5) via [0,0,0,0,0,1,1] = (word 235648504 1704180656 2054694739 1728022214 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain05Checkpoint102
#print axioms TerminalMain05Checkpoint102
theorem TerminalMain05Checkpoint155 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 5) via [0,0] = (word 1820255867 1395107294 2011589535 1531745504 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain05Checkpoint155
#print axioms TerminalMain05Checkpoint155
theorem TerminalMain05 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 5) via [] = (word 1822942580 1684004796 1590672686 2083474806 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain05
#print axioms TerminalMain05
terminal_cell TerminalMain05 cell_key "lane;5"
end AspisRefine.PinnedArithmetic
