import AspisPinnedTerminalPattern01
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern02 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 2) via [] = (word 1494547070 730191311 1011966729 598202439 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern02
#print axioms TerminalPattern02
terminal_cell TerminalPattern02 cell_key "pattern;2"
end AspisRefine.PinnedArithmetic
