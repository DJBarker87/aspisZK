import AspisPinnedTerminalMain05
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain06Checkpoint67 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 6) via [0,0,0] = (word 1428676460 2013512007 739489928 1202604419 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain06Checkpoint67
#print axioms TerminalMain06Checkpoint67
theorem TerminalMain06Checkpoint83 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 6) via [0,0,1,1] = (word 1372522633 1252622207 1034542288 1765568252 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain06Checkpoint83
#print axioms TerminalMain06Checkpoint83
theorem TerminalMain06 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 6) via [] = (word 1326519616 1746631298 1235204897 1586453143 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain06
#print axioms TerminalMain06
terminal_cell TerminalMain06 cell_key "lane;6"
end AspisRefine.PinnedArithmetic
