import AspisPinnedTerminalMain19
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain20Checkpoint52 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 20) via [0,0,0] = (word 548048223 1807015422 1100374478 289825174 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain20Checkpoint52
#print axioms TerminalMain20Checkpoint52
theorem TerminalMain20Checkpoint57 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 20) via [0,0,1,1] = (word 1684434684 836438602 52521568 1773308191 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain20Checkpoint57
#print axioms TerminalMain20Checkpoint57
theorem TerminalMain20Checkpoint64 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 20) via [0,1,1] = (word 2101532018 700820763 1032206293 1754476226 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain20Checkpoint64
#print axioms TerminalMain20Checkpoint64
theorem TerminalMain20Checkpoint71 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 20) via [1,1] = (word 439488620 289370934 1851308203 1697127517 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain20Checkpoint71
#print axioms TerminalMain20Checkpoint71
theorem TerminalMain20 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 20) via [] = (word 1218433685 1448163152 1139227371 1482656125 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain20
#print axioms TerminalMain20
terminal_cell TerminalMain20 cell_key "lane;20"
end AspisRefine.PinnedArithmetic
