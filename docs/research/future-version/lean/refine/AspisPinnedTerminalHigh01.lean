import AspisPinnedTerminalHigh00
import AspisPinnedTerminalNumeric106
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh01Checkpoint183 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 1) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 2032026139 2140623795 131083384 1176240145 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh01Checkpoint183
#print axioms TerminalHigh01Checkpoint183
theorem TerminalHigh01Checkpoint186 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 1) via [1,1,1,1,1,1,1,1,1,1] = (word 1821645994 524125071 394374524 765300369 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh01Checkpoint186
#print axioms TerminalHigh01Checkpoint186
theorem TerminalHigh01Checkpoint189 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 1) via [1,1,1,1,1,1,1] = (word 1949623860 670991318 2073841914 1166331856 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh01Checkpoint189
#print axioms TerminalHigh01Checkpoint189
theorem TerminalHigh01Checkpoint192 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 1) via [1,1,1,1] = (word 878576011 1041701879 370363104 531867727 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh01Checkpoint192
#print axioms TerminalHigh01Checkpoint192
theorem TerminalHigh01Checkpoint195 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 1) via [1] = (word 2050856595 1675105066 451209641 792264493 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh01Checkpoint195
#print axioms TerminalHigh01Checkpoint195
theorem TerminalHigh01 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 1) via [] = (word 624207306 849924613 966368966 1168234743 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh01
#print axioms TerminalHigh01
terminal_cell TerminalHigh01 cell_key "high;1"
end AspisRefine.PinnedArithmetic
