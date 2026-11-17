import AspisPinnedTerminalHigh21
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh22Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 22) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 864660859 933936519 1606835944 257295737 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh22Checkpoint182
#print axioms TerminalHigh22Checkpoint182
theorem TerminalHigh22Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 22) via [1,1,1,1,1,1,1,1,1] = (word 1585544336 1214953067 1036274149 1712600748 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh22Checkpoint185
#print axioms TerminalHigh22Checkpoint185
theorem TerminalHigh22Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 22) via [1,1,1,1,1,1] = (word 1215118133 522296817 591940849 823934062 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh22Checkpoint188
#print axioms TerminalHigh22Checkpoint188
theorem TerminalHigh22Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 22) via [1,1,1] = (word 1194984906 472553274 541675965 854545525 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh22Checkpoint191
#print axioms TerminalHigh22Checkpoint191
theorem TerminalHigh22 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 22) via [] = (word 925144105 1923944531 542283647 689975955 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh22
#print axioms TerminalHigh22
terminal_cell TerminalHigh22 cell_key "high;22"
end AspisRefine.PinnedArithmetic
