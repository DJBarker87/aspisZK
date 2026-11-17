import AspisPinnedTerminalCopyCW1
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
attribute [local irreducible] R0P.g2High R0P.g2Low R0P.copyPatternValuesLiteral
theorem TerminalCopyActiveCheckpoint61 : terminal_subterm% (R0P.copyActiveLiteral AspisRefine.PinnedArithmetic.TerminalCopySelectors) via [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = (word 159790128 1444166705 1303590025 895511319 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyActiveCheckpoint61
#print axioms TerminalCopyActiveCheckpoint61
theorem TerminalCopyActiveCheckpoint115 : terminal_subterm% (R0P.copyActiveLiteral AspisRefine.PinnedArithmetic.TerminalCopySelectors) via [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = (word 1659624856 2024606118 2016991176 1892531223 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyActiveCheckpoint115
#print axioms TerminalCopyActiveCheckpoint115
theorem TerminalCopyActiveCheckpoint171 : terminal_subterm% (R0P.copyActiveLiteral AspisRefine.PinnedArithmetic.TerminalCopySelectors) via [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = (word 1239836074 1679949949 1041225669 1495210366 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyActiveCheckpoint171
#print axioms TerminalCopyActiveCheckpoint171
theorem TerminalCopyActiveCheckpoint227 : terminal_subterm% (R0P.copyActiveLiteral AspisRefine.PinnedArithmetic.TerminalCopySelectors) via [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = (word 1222727029 1713063390 1123010028 1183041805 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyActiveCheckpoint227
#print axioms TerminalCopyActiveCheckpoint227
theorem TerminalCopyActiveCheckpoint281 : terminal_subterm% (R0P.copyActiveLiteral AspisRefine.PinnedArithmetic.TerminalCopySelectors) via [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = (word 1011347343 2051260937 1016022699 1735323319 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyActiveCheckpoint281
#print axioms TerminalCopyActiveCheckpoint281
theorem TerminalCopyActiveCheckpoint352 : terminal_subterm% (R0P.copyActiveLiteral AspisRefine.PinnedArithmetic.TerminalCopySelectors) via [0,0,0,0,0,0] = (word 2026937017 577552603 1212951025 128351551 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyActiveCheckpoint352
#print axioms TerminalCopyActiveCheckpoint352
theorem TerminalCopyActiveCheckpoint407 : terminal_subterm% (R0P.copyActiveLiteral AspisRefine.PinnedArithmetic.TerminalCopySelectors) via [0] = (word 282457385 1152934008 509939461 375348449 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyActiveCheckpoint407
#print axioms TerminalCopyActiveCheckpoint407
theorem TerminalCopyActive : terminal_subterm% (R0P.copyActiveLiteral AspisRefine.PinnedArithmetic.TerminalCopySelectors) via [] = (word 1710844757 1924038304 949748485 1524831736 0 0 0 0) := by terminal_certificate
terminal_fact TerminalCopyActive
#print axioms TerminalCopyActive
end AspisRefine.PinnedArithmetic
