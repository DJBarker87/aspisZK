import AspisPinnedTree2Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree2Level16_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree2Live16.length tree2Live16 tree2Tail242)).2 =
      some (tree2Live17,tree2Tail243) := by
  have step1 : (eval H (runLevel 0 [] tree2Tail243)).2 = some ([],tree2Tail243) := level_nil H _ _
  have step0 : (eval H (runLevel 1 [(0,reply1078)] tree2Tail242)).2 = some ([(0,reply1079)],tree2Tail243) := by
    exact level_single H 0 0 reply1078 reply1079 [] tree2Word242 tree2Tail243 ([],tree2Tail243) (by rfl) tree2Word242_length (by change H request1079 = reply1079; exact recorded_answer1079 H h) step1
  exact step0
#print axioms tree2Level16_of_recorded
end AspisRefine.Pinned
