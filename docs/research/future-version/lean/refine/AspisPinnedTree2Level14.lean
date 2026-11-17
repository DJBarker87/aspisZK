import AspisPinnedTree2Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree2Level14_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree2Live14.length tree2Live14 tree2Tail242)).2 =
      some (tree2Live15,tree2Tail242) := by
  have step2 : (eval H (runLevel 2 [] tree2Tail242)).2 = some ([],tree2Tail242) := level_nil H _ _
  have step1 : (eval H (runLevel 3 [(2,reply1074),(3,reply1075)] tree2Tail242)).2 = some ([(1,reply1077)],tree2Tail242) := by
    exact level_pair H 2 2 3 reply1074 reply1075 reply1077 [] tree2Tail242 ([],tree2Tail242) (by constructor <;> omega) (by change H request1077 = reply1077; exact recorded_answer1077 H h) step2
  have step0 : (eval H (runLevel 4 [(0,reply1072),(1,reply1073),(2,reply1074),(3,reply1075)] tree2Tail242)).2 = some ([(0,reply1076),(1,reply1077)],tree2Tail242) := by
    exact level_pair H 3 0 1 reply1072 reply1073 reply1076 [(2,reply1074),(3,reply1075)] tree2Tail242 ([(1,reply1077)],tree2Tail242) (by constructor <;> omega) (by change H request1076 = reply1076; exact recorded_answer1076 H h) step1
  exact step0
#print axioms tree2Level14_of_recorded
end AspisRefine.Pinned
