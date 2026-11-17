import AspisPinnedTerminalCopyActive
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
attribute [local irreducible] R0P.copyResidual TerminalCopyRow
theorem TerminalCopyResidual : R0P.copyResidual TerminalCopyRow (PinnedY 0 26) (TerminalChallenges 1) = (word 1618885947 189125509 772625169 147752086 0 0 0 0) := by
  rw [terminal_copy_residual_shape,TerminalCopyPV0,TerminalCopyPV1,TerminalCopyPW0,TerminalCopyPW1,TerminalCopyCV0,TerminalCopyCV1,TerminalCopyCW0,TerminalCopyCW1]
  terminal_certificate
#print axioms TerminalCopyResidual
theorem TerminalMain28 : terminalLane 28 = (word 682062329 1628314373 705830446 536074747 0 0 0 0) := by
  rw [terminal_copy_lane_shape,TerminalCopyActive,TerminalCopyResidual]
  terminal_certificate
terminal_fact TerminalMain28
terminal_cell TerminalMain28 cell_key "lane;28"
#print axioms TerminalMain28
end AspisRefine.PinnedArithmetic
