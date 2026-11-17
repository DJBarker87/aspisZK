import AspisPinnedTerminalHigh59
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh60Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 60) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 2097421999 447069751 1634748931 1528573862 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh60Checkpoint181
#print axioms TerminalHigh60Checkpoint181
theorem TerminalHigh60Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 60) via [1,1,1,1,1,1,1,1] = (word 277845138 93954757 1274737503 344950181 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh60Checkpoint185
#print axioms TerminalHigh60Checkpoint185
theorem TerminalHigh60Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 60) via [1,1,1,1] = (word 1544699476 752102871 2025731224 614205352 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh60Checkpoint189
#print axioms TerminalHigh60Checkpoint189
theorem TerminalHigh60Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 60) via [1] = (word 1904194245 652213522 672411931 1021513228 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh60Checkpoint192
#print axioms TerminalHigh60Checkpoint192
theorem TerminalHigh60 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 60) via [] = (word 50542208 1214339204 398276428 173777122 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh60
#print axioms TerminalHigh60
terminal_cell TerminalHigh60 cell_key "high;60"
end AspisRefine.PinnedArithmetic
