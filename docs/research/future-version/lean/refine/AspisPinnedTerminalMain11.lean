import AspisPinnedTerminalMain10
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain11Checkpoint115 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 11) via [0,0,0,0,1,1] = (word 235648504 1704180656 2054694739 1728022214 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain11Checkpoint115
#print axioms TerminalMain11Checkpoint115
theorem TerminalMain11Checkpoint131 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 11) via [0] = (word 1391616764 1072183069 1781559694 1786598089 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain11Checkpoint131
#print axioms TerminalMain11Checkpoint131
theorem TerminalMain11 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 11) via [] = (word 1021136841 1174532567 1337531004 569066769 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain11
#print axioms TerminalMain11
terminal_cell TerminalMain11 cell_key "lane;11"
end AspisRefine.PinnedArithmetic
