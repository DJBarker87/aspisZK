import AspisPinnedTerminalMain20
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain21Checkpoint52 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 21) via [0,0,0] = (word 1248807953 54152893 2097835713 458528797 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain21Checkpoint52
#print axioms TerminalMain21Checkpoint52
theorem TerminalMain21Checkpoint57 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 21) via [0,0,1,1] = (word 22987078 532607471 843422232 1553391898 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain21Checkpoint57
#print axioms TerminalMain21Checkpoint57
theorem TerminalMain21Checkpoint64 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 21) via [0,1,1] = (word 903976886 188406264 1113140196 425574838 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain21Checkpoint64
#print axioms TerminalMain21Checkpoint64
theorem TerminalMain21Checkpoint71 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 21) via [1,1] = (word 2105450844 2011231493 1170594156 323740455 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain21Checkpoint71
#print axioms TerminalMain21Checkpoint71
theorem TerminalMain21 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 21) via [] = (word 698830970 1911394053 1584672855 1448324490 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain21
#print axioms TerminalMain21
terminal_cell TerminalMain21 cell_key "lane;21"
end AspisRefine.PinnedArithmetic
