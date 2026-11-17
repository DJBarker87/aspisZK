import AspisPinnedTerminalMain03
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalMain04Checkpoint102 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 4) via [0,0,0,0,0,1,1] = (word 235648504 1704180656 2054694739 1728022214 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain04Checkpoint102
#print axioms TerminalMain04Checkpoint102
theorem TerminalMain04Checkpoint155 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 4) via [0,0] = (word 527610229 246893352 201862418 988091682 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain04Checkpoint155
#print axioms TerminalMain04Checkpoint155
theorem TerminalMain04 : terminal_subterm% (AspisRefine.PinnedArithmetic.terminalLane 4) via [] = (word 223772325 2116213173 2072724097 1894515717 0 0 0 0) := by terminal_certificate
terminal_fact TerminalMain04
#print axioms TerminalMain04
terminal_cell TerminalMain04 cell_key "lane;4"
end AspisRefine.PinnedArithmetic
