import AspisPinnedTerminalPattern07
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern08 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 8) via [] = (word 1353744847 449323026 999824247 1764317647 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern08
#print axioms TerminalPattern08
terminal_cell TerminalPattern08 cell_key "pattern;8"
end AspisRefine.PinnedArithmetic
