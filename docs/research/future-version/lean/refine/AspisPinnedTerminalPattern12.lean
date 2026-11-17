import AspisPinnedTerminalPattern11
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern12 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 12) via [] = (word 97397371 1065564307 1034556114 2103735357 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern12
#print axioms TerminalPattern12
terminal_cell TerminalPattern12 cell_key "pattern;12"
end AspisRefine.PinnedArithmetic
