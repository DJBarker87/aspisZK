import AspisPinnedTerminalHigh22
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh23Checkpoint181 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 23) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1439129318 2095630444 105701900 1773146996 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh23Checkpoint181
#print axioms TerminalHigh23Checkpoint181
theorem TerminalHigh23Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 23) via [1,1,1,1,1,1,1,1] = (word 348108618 1692204831 1403258445 862051562 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh23Checkpoint185
#print axioms TerminalHigh23Checkpoint185
theorem TerminalHigh23Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 23) via [1,1,1,1] = (word 683151364 143658696 1203101348 21241977 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh23Checkpoint189
#print axioms TerminalHigh23Checkpoint189
theorem TerminalHigh23Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 23) via [1] = (word 1968170418 426424237 1540739841 1936258390 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh23Checkpoint192
#print axioms TerminalHigh23Checkpoint192
theorem TerminalHigh23 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 23) via [] = (word 777262706 891669494 683060035 1960853690 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh23
#print axioms TerminalHigh23
terminal_cell TerminalHigh23 cell_key "high;23"
end AspisRefine.PinnedArithmetic
