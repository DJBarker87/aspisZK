import AspisPinnedTerminalMain09
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain10Checkpoint115 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 10) via [0,0,0,0,1,1] = (word 235648504 1704180656 2054694739 1728022214 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain10Checkpoint115
#print axioms TerminalMain10Checkpoint115
theorem TerminalMain10Checkpoint131 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 10) via [0] = (word 1492950124 1607840667 1561145065 481655775 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain10Checkpoint131
#print axioms TerminalMain10Checkpoint131
theorem TerminalMain10 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 10) via [] = (word 1893531988 193713860 1430109675 2112948751 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain10
#print axioms TerminalMain10
terminal_cell TerminalMain10 cell_key "lane;10"
end AspisRefine.PinnedArithmetic
