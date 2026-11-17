import AspisPinnedTerminalPattern09
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern10 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 10) via [] = (word 269238221 1419208700 1956771776 377650478 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern10
#print axioms TerminalPattern10
terminal_cell TerminalPattern10 cell_key "pattern;10"
end AspisRefine.PinnedArithmetic
