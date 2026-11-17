import AspisPinnedTerminalPattern08
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern09 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 9) via [] = (word 1304493434 2142659121 1023944117 1423798833 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern09
#print axioms TerminalPattern09
terminal_cell TerminalPattern09 cell_key "pattern;9"
end AspisRefine.PinnedArithmetic
