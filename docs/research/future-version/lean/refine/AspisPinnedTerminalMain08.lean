import AspisPinnedTerminalMain07
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain08 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 8) via [] = (word 1222072761 673355752 762708795 1507282565 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain08
#print axioms TerminalMain08
terminal_cell TerminalMain08 cell_key "lane;8"
end AspisRefine.PinnedArithmetic
