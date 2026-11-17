import AspisPinnedMergedTree0
import AspisPinnedMergedTree1
import AspisPinnedMergedTree2
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
/-- All three unchanged merged slots under the sole finite-answer condition.
For real SHA-256 that condition is MEASURED, not proved by this theorem. -/
theorem merged_all_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (AspisOneTx.verifyMergedAll pinnedParsed pinnedQueries)).2 = true := by
  simp only [AspisOneTx.verifyMergedAll, AspisOneTx.mergedPrograms, List.map_cons,
    List.map_nil, OraclePortShortCircuit.short, eval_bind,
    merged_tree0_of_recorded H h, merged_tree1_of_recorded H h,
    merged_tree2_of_recorded H h, ite_true, eval]
#print axioms merged_all_of_recorded
end AspisRefine.Pinned
