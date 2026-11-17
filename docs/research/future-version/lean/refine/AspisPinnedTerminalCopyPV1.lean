import AspisPinnedTerminalCopyPV0
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalCopyPV1Checkpoint96 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.producerValues 1) via [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = (word 2014571337 1054973204 601376385 798797923 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyPV1Checkpoint96
#print axioms TerminalCopyPV1Checkpoint96
theorem TerminalCopyPV1Checkpoint192 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.producerValues 1) via [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = (word 746396314 522037770 522821735 2125811216 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyPV1Checkpoint192
#print axioms TerminalCopyPV1Checkpoint192
theorem TerminalCopyPV1Checkpoint288 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.producerValues 1) via [0,0,0,0,0,0,0,0,0,0] = (word 707805653 2081154295 2117020692 1882108592 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyPV1Checkpoint288
#print axioms TerminalCopyPV1Checkpoint288
theorem TerminalCopyPV1 : terminal_subterm% (AspisRefine.PinnedArithmetic.TerminalCopyRow.producerValues 1) via [] = (word 254924116 941797598 1852989061 1680784337 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyPV1
#print axioms TerminalCopyPV1
end AspisRefine.PinnedArithmetic
