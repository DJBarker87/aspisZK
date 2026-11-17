import AspisPinnedTerminalHigh58
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh59Checkpoint180 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 59) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1255086597 1170684868 1554607736 870479764 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh59Checkpoint180
#print axioms TerminalHigh59Checkpoint180
theorem TerminalHigh59Checkpoint184 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 59) via [1,1,1,1,1,1,1,1] = (word 1296462415 244324711 1682133545 1255152217 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh59Checkpoint184
#print axioms TerminalHigh59Checkpoint184
theorem TerminalHigh59Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 59) via [1,1,1,1] = (word 1288998593 1666998075 880323532 1670527276 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh59Checkpoint188
#print axioms TerminalHigh59Checkpoint188
theorem TerminalHigh59 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 59) via [] = (word 491586931 1511650223 821421527 1891367164 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh59
#print axioms TerminalHigh59
terminal_cell TerminalHigh59 cell_key "high;59"
end AspisRefine.PinnedArithmetic
