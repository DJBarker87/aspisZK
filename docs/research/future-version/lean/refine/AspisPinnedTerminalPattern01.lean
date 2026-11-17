import AspisPinnedTerminalPattern00
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern01 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 1) via [] = (word 1396491883 2068741293 2144898691 1919228511 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern01
#print axioms TerminalPattern01
terminal_cell TerminalPattern01 cell_key "pattern;1"
end AspisRefine.PinnedArithmetic
