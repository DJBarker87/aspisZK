import AspisPinnedTerminalHigh31
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh32Checkpoint183 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 32) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 1237096856 57498316 80793871 1169872548 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh32Checkpoint183
#print axioms TerminalHigh32Checkpoint183
theorem TerminalHigh32Checkpoint186 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 32) via [1,1,1,1,1,1,1,1,1,1] = (word 1133343779 1615328456 671513413 815191041 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh32Checkpoint186
#print axioms TerminalHigh32Checkpoint186
theorem TerminalHigh32Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 32) via [1,1,1,1,1,1,1] = (word 2009004247 248210448 1165793197 131766496 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh32Checkpoint189
#print axioms TerminalHigh32Checkpoint189
theorem TerminalHigh32Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 32) via [1,1,1,1] = (word 611929332 2086358938 212873324 416849858 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh32Checkpoint192
#print axioms TerminalHigh32Checkpoint192
theorem TerminalHigh32Checkpoint195 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 32) via [1] = (word 113723915 556895652 2113760231 272802444 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh32Checkpoint195
#print axioms TerminalHigh32Checkpoint195
theorem TerminalHigh32 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 32) via [] = (word 1562107616 1515012359 205161079 1115881326 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh32
#print axioms TerminalHigh32
terminal_cell TerminalHigh32 cell_key "high;32"
end AspisRefine.PinnedArithmetic
