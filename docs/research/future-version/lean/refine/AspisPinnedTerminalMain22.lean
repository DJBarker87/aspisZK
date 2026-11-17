import AspisPinnedTerminalMain21
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain22Checkpoint52 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 22) via [0,0,0] = (word 1756396636 805554341 866512551 391268937 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain22Checkpoint52
#print axioms TerminalMain22Checkpoint52
theorem TerminalMain22Checkpoint57 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 22) via [0,0,1,1] = (word 690725897 1365516509 592006257 1065574725 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain22Checkpoint57
#print axioms TerminalMain22Checkpoint57
theorem TerminalMain22Checkpoint64 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 22) via [0,1,1] = (word 1501318605 1655238242 440577843 934538253 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain22Checkpoint64
#print axioms TerminalMain22Checkpoint64
theorem TerminalMain22Checkpoint71 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 22) via [1,1] = (word 415508782 1226338807 1026766580 667732896 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain22Checkpoint71
#print axioms TerminalMain22Checkpoint71
theorem TerminalMain22 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 22) via [] = (word 122748835 896767557 75917624 906538571 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain22
#print axioms TerminalMain22
terminal_cell TerminalMain22 cell_key "lane;22"
end AspisRefine.PinnedArithmetic
