import AspisPinnedTerminalMain12
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain13Checkpoint42 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 13) via [0] = (word 839771025 32709392 2001281548 842988148 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain13Checkpoint42
#print axioms TerminalMain13Checkpoint42
theorem TerminalMain13 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 13) via [] = (word 765612953 2030602925 592797329 1524064353 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain13
#print axioms TerminalMain13
terminal_cell TerminalMain13 cell_key "lane;13"
end AspisRefine.PinnedArithmetic
