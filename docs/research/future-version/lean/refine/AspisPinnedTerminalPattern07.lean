import AspisPinnedTerminalPattern06
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern07 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 7) via [] = (word 230202636 112302872 382539427 1080286866 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern07
#print axioms TerminalPattern07
terminal_cell TerminalPattern07 cell_key "pattern;7"
end AspisRefine.PinnedArithmetic
