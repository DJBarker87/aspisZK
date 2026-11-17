import AspisPinnedTerminalCopyPW0
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalCopyPW1Checkpoint89 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.producerWeights 1) via [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = (word 2012893657 723455864 1676498302 80120795 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyPW1Checkpoint89
#print axioms TerminalCopyPW1Checkpoint89
theorem TerminalCopyPW1Checkpoint171 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.producerWeights 1) via [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = (word 629688164 1718256762 2108191764 1463620609 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyPW1Checkpoint171
#print axioms TerminalCopyPW1Checkpoint171
theorem TerminalCopyPW1Checkpoint246 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.producerWeights 1) via [0] = (word 56542562 1280463086 1274707943 1690480476 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyPW1Checkpoint246
#print axioms TerminalCopyPW1Checkpoint246
theorem TerminalCopyPW1 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.producerWeights 1) via [] = (word 1033736763 1608193736 1258804186 1624537235 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyPW1
#print axioms TerminalCopyPW1
end AspisRefine.PinnedArithmetic
