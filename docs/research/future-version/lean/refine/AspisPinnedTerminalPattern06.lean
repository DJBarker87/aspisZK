import AspisPinnedTerminalPattern05
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern06 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 6) via [] = (word 420023203 83599037 2020957740 679558223 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern06
#print axioms TerminalPattern06
terminal_cell TerminalPattern06 cell_key "pattern;6"
end AspisRefine.PinnedArithmetic
