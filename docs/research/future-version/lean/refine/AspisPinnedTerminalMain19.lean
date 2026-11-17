import AspisPinnedTerminalMain18
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain19Checkpoint52 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 19) via [0,0,0] = (word 845980679 230854268 1892011957 1532833147 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain19Checkpoint52
#print axioms TerminalMain19Checkpoint52
theorem TerminalMain19Checkpoint57 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 19) via [0,0,1,1] = (word 425797087 1944081282 122750039 226223551 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain19Checkpoint57
#print axioms TerminalMain19Checkpoint57
theorem TerminalMain19Checkpoint64 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 19) via [0,1,1] = (word 1274950956 1757637487 227769040 7670271 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain19Checkpoint64
#print axioms TerminalMain19Checkpoint64
theorem TerminalMain19Checkpoint71 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 19) via [1,1] = (word 1751997567 1267793744 1844062884 186575455 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain19Checkpoint71
#print axioms TerminalMain19Checkpoint71
theorem TerminalMain19 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 19) via [] = (word 1427520706 106343956 1672945618 870250946 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain19
#print axioms TerminalMain19
terminal_cell TerminalMain19 cell_key "lane;19"
end AspisRefine.PinnedArithmetic
