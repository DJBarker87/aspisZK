import AspisPinnedTerminalPattern02
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern03 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 3) via [] = (word 415152353 298641835 1213749977 325492596 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern03
#print axioms TerminalPattern03
terminal_cell TerminalPattern03 cell_key "pattern;3"
end AspisRefine.PinnedArithmetic
