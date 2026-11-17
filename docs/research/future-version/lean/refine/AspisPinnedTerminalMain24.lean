import AspisPinnedTerminalMain23
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain24Checkpoint54 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 24) via [0,0,1] = (word 265509234 592246594 1863251590 769179673 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain24Checkpoint54
#print axioms TerminalMain24Checkpoint54
theorem TerminalMain24Checkpoint55 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 24) via [0,0] = (word 1398523110 1391163382 86692996 2027001404 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain24Checkpoint55
#print axioms TerminalMain24Checkpoint55
theorem TerminalMain24 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 24) via [] = (word 906463346 634703201 751105061 1291346952 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain24
#print axioms TerminalMain24
terminal_cell TerminalMain24 cell_key "lane;24"
end AspisRefine.PinnedArithmetic
