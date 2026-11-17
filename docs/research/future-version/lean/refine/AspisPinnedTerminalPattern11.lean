import AspisPinnedTerminalPattern10
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern11 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 11) via [] = (word 1720942329 924745122 1469321803 998907896 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern11
#print axioms TerminalPattern11
terminal_cell TerminalPattern11 cell_key "pattern;11"
end AspisRefine.PinnedArithmetic
