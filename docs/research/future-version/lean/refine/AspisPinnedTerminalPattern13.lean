import AspisPinnedTerminalPattern12
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern13 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 13) via [] = (word 1357799285 1247523125 945568791 393602648 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern13
#print axioms TerminalPattern13
terminal_cell TerminalPattern13 cell_key "pattern;13"
end AspisRefine.PinnedArithmetic
