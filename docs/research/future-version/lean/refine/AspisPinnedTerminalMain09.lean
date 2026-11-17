import AspisPinnedTerminalMain08
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain09 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 9) via [] = (word 1203225024 1837466369 165522619 411664066 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain09
#print axioms TerminalMain09
terminal_cell TerminalMain09 cell_key "lane;9"
end AspisRefine.PinnedArithmetic
