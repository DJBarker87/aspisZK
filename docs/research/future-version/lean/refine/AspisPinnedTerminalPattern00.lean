import AspisPinnedTerminalLow15
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
theorem TerminalPattern00Checkpoint48 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 0) via [0,0,0,0,0,0,0,0] = (word 1396491883 2068741293 2144898691 1919228511 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern00Checkpoint48
#print axioms TerminalPattern00Checkpoint48
theorem TerminalPattern00Checkpoint72 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 0) via [0,0,0,0] = (word 1378478936 869923271 1900852698 666434612 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern00Checkpoint72
#print axioms TerminalPattern00Checkpoint72
theorem TerminalPattern00Checkpoint90 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 0) via [0] = (word 1952300051 297946229 1302551133 1354278318 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern00Checkpoint90
#print axioms TerminalPattern00Checkpoint90
theorem TerminalPattern00 : terminal_subterm% (R0P.copyPatternValuesLiteral AspisRefine.PinnedArithmetic.terminalOpenings.z (AspisRefine.PinnedArithmetic.TerminalChallenges 0) 0) via [] = (word 296237948 934222671 414298709 672758443 0 0 0 0) := by terminal_certificate
terminal_fact TerminalPattern00
#print axioms TerminalPattern00
terminal_cell TerminalPattern00 cell_key "pattern;0"
end AspisRefine.PinnedArithmetic
