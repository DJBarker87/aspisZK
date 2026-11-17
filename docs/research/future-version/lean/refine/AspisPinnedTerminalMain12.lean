import AspisPinnedTerminalMain11
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain12Checkpoint41 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 12) via [0] = (word 1616602842 667174145 429372854 1990222025 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain12Checkpoint41
#print axioms TerminalMain12Checkpoint41
theorem TerminalMain12 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 12) via [] = (word 855944747 1202764873 1931444546 354363919 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain12
#print axioms TerminalMain12
terminal_cell TerminalMain12 cell_key "lane;12"
end AspisRefine.PinnedArithmetic
