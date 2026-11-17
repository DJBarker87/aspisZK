import AspisPinnedTerminalHigh57
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh58Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 58) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 448817166 1590503845 1981600439 1448749242 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh58Checkpoint181
#print axioms TerminalHigh58Checkpoint181
theorem TerminalHigh58Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 58) via [1,1,1,1,1,1,1,1] = (word 1253876204 1091644760 1804996420 783201594 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh58Checkpoint185
#print axioms TerminalHigh58Checkpoint185
theorem TerminalHigh58Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 58) via [1,1,1,1] = (word 1803583121 351120621 1754172801 342815245 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh58Checkpoint189
#print axioms TerminalHigh58Checkpoint189
theorem TerminalHigh58Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 58) via [1] = (word 644643546 642832666 1851117209 1589111034 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh58Checkpoint192
#print axioms TerminalHigh58Checkpoint192
theorem TerminalHigh58 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 58) via [] = (word 1913013343 756965938 874039662 622379396 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh58
#print axioms TerminalHigh58
terminal_cell TerminalHigh58 cell_key "high;58"
end AspisRefine.PinnedArithmetic
