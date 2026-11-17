import AspisPinnedTerminalCopyShape
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower

def TerminalCopySelectors := R0P.copySelectors terminalSelector
def TerminalCopyRow : R0P.CopyRowExtension WideExact :=
  terminal_copy_row_of terminalOpenings.z TerminalCopySelectors (TerminalChallenges 0)
    terminalPublic.nextPairIndex terminalPublic.variant

attribute [local irreducible] R0P.copyEvaluateWithSelectors R0P.copyResidual

theorem terminal_copy_lane_shape : terminalLane 28 =
    R0P.copyActiveLiteral TerminalCopySelectors *
      R0P.copyResidual TerminalCopyRow (PinnedY 0 26) (TerminalChallenges 1) := by
  change (R0P.copyEvaluateWithSelectors terminalOpenings.z (PinnedY 0 26)
    TerminalCopySelectors (TerminalChallenges 0) (TerminalChallenges 1)
    terminalPublic.nextPairIndex terminalPublic.variant).1 = _
  exact terminal_copy_evaluate_shape ..
#print axioms terminal_copy_lane_shape
end AspisRefine.PinnedArithmetic
