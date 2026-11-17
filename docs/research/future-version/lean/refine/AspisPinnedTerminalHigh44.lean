import AspisPinnedTerminalHigh43
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalHigh44Checkpoint182 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 44) via [1,1,1,1,1,1,1,1,1,1,1,1] = (word 367630095 963452005 1866133069 1192487278 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh44Checkpoint182
#print axioms TerminalHigh44Checkpoint182
theorem TerminalHigh44Checkpoint185 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 44) via [1,1,1,1,1,1,1,1,1] = (word 234614344 1208067046 1714707044 1557649724 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh44Checkpoint185
#print axioms TerminalHigh44Checkpoint185
theorem TerminalHigh44Checkpoint188 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 44) via [1,1,1,1,1,1] = (word 1370772556 96980980 1553830815 1819465446 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh44Checkpoint188
#print axioms TerminalHigh44Checkpoint188
theorem TerminalHigh44Checkpoint191 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 44) via [1,1,1] = (word 1842325730 2032605122 150408784 359082306 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh44Checkpoint191
#print axioms TerminalHigh44Checkpoint191
theorem TerminalHigh44 : terminal_subterm% (R0P.g2High AspisRefine.PinnedArithmetic.terminalSelector 44) via [] = (word 1859736409 641464504 1523152185 600195695 0 0 0 0) := by terminal_certificate
terminal_fact TerminalHigh44
#print axioms TerminalHigh44
terminal_cell TerminalHigh44 cell_key "high;44"
end AspisRefine.PinnedArithmetic
