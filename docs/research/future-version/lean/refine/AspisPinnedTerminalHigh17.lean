import AspisPinnedTerminalHigh16
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh17Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 17) via [1,1,1,1,1,1,1,1,1,1,1,1,1] = (word 2120958968 899112686 953250960 1656993815 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh17Checkpoint182
#print axioms TerminalHigh17Checkpoint182
theorem TerminalHigh17Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 17) via [1,1,1,1,1,1,1,1,1,1] = (word 1593420835 644851596 910097965 524267507 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh17Checkpoint185
#print axioms TerminalHigh17Checkpoint185
theorem TerminalHigh17Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 17) via [1,1,1,1,1,1,1] = (word 708236849 1748910907 940152621 2119843247 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh17Checkpoint188
#print axioms TerminalHigh17Checkpoint188
theorem TerminalHigh17Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 17) via [1,1,1,1] = (word 1466834779 64934313 1377334817 141395642 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh17Checkpoint191
#print axioms TerminalHigh17Checkpoint191
theorem TerminalHigh17Checkpoint194 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 17) via [1] = (word 98449649 1802157716 2023174201 1472278638 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh17Checkpoint194
#print axioms TerminalHigh17Checkpoint194
theorem TerminalHigh17 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 17) via [] = (word 1985353662 1009253025 1012129736 1494230021 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh17
#print axioms TerminalHigh17
terminal_cell TerminalHigh17 cell_key "high;17"
end AspisRefine.PinnedArithmetic
