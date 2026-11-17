import AspisPinnedTerminalPattern03
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern04 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 4) via [] = (word 101097559 707882684 616941163 9917316 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern04
#print axioms TerminalPattern04
terminal_cell TerminalPattern04 cell_key "pattern;4"
end AspisRefine.PinnedArithmetic
