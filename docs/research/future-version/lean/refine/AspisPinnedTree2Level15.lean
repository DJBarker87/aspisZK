import AspisPinnedTree2Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree2Level15_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree2Live15.length tree2Live15 tree2Tail242)).2 =
      some (tree2Live16,tree2Tail242) := by
  have step1 : (eval H (runLevel 1 [] tree2Tail242)).2 = some ([],tree2Tail242) := level_nil H _ _
  have step0 : (eval H (runLevel 2 [(0,reply1076),(1,reply1077)] tree2Tail242)).2 = some ([(0,reply1078)],tree2Tail242) := by
    exact level_pair H 1 0 1 reply1076 reply1077 reply1078 [] tree2Tail242 ([],tree2Tail242) (by constructor <;> omega) (by change H request1078 = reply1078; exact recorded_answer1078 H h) step1
  exact step0
#print axioms tree2Level15_of_recorded
end AspisRefine.Pinned
