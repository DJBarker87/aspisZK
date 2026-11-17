import AspisPinnedTerminalPreflightCells
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh00Checkpoint184 : terminal_subterm% (R0P.g2High terminalSelector 0) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1170065011 1231667314 1583099581 1863386515 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh00Checkpoint184
#print axioms TerminalHigh00Checkpoint184
end AspisRefine.PinnedArithmetic
