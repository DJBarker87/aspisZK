import AspisPinnedTerminalHigh20
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh21Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 21) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 1205087231 863118646 1184915669 700442885 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh21Checkpoint182
#print axioms TerminalHigh21Checkpoint182
theorem TerminalHigh21Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 21) via [1,1,1,1,1,1,1,1,1] = (word 1377345570 1878926071 278155469 1222447118 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh21Checkpoint185
#print axioms TerminalHigh21Checkpoint185
theorem TerminalHigh21Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 21) via [1,1,1,1,1,1] = (word 1445618038 611250315 1090612258 1758641060 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh21Checkpoint188
#print axioms TerminalHigh21Checkpoint188
theorem TerminalHigh21Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 21) via [1,1,1] = (word 532142813 292383064 918218493 262187489 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh21Checkpoint191
#print axioms TerminalHigh21Checkpoint191
theorem TerminalHigh21 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 21) via [] = (word 1191713220 1615135586 1463108703 1059814827 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh21
#print axioms TerminalHigh21
terminal_cell TerminalHigh21 cell_key "high;21"
end AspisRefine.PinnedArithmetic
