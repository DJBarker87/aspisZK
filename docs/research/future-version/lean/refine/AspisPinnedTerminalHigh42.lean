import AspisPinnedTerminalHigh41
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh42Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 42) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 653528578 1430777443 1273034614 1626071252 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh42Checkpoint182
#print axioms TerminalHigh42Checkpoint182
theorem TerminalHigh42Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 42) via [1,1,1,1,1,1,1,1,1] = (word 800658199 1744118995 1505735176 415097103 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh42Checkpoint185
#print axioms TerminalHigh42Checkpoint185
theorem TerminalHigh42Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 42) via [1,1,1,1,1,1] = (word 1072311933 1946108259 384855522 675514319 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh42Checkpoint188
#print axioms TerminalHigh42Checkpoint188
theorem TerminalHigh42Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 42) via [1,1,1] = (word 2049527574 1725820359 1862548369 525274968 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh42Checkpoint191
#print axioms TerminalHigh42Checkpoint191
theorem TerminalHigh42 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 42) via [] = (word 200490390 1556371865 1682041332 1688053076 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh42
#print axioms TerminalHigh42
terminal_cell TerminalHigh42 cell_key "high;42"
end AspisRefine.PinnedArithmetic
