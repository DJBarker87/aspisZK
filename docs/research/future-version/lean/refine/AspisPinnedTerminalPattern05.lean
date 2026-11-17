import AspisPinnedTerminalPattern04
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern05 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 5) via [] = (word 1415643990 2132692952 886206716 581738371 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern05
#print axioms TerminalPattern05
terminal_cell TerminalPattern05 cell_key "pattern;5"
end AspisRefine.PinnedArithmetic
