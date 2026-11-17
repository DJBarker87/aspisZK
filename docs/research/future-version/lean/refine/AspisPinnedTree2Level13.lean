import AspisPinnedTree2Data
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree2Level13_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (runLevel tree2Live13.length tree2Live13 tree2Tail242)).2 =
      some (tree2Live14,tree2Tail242) := by
  have step4 : (eval H (runLevel 4 [] tree2Tail242)).2 = some ([],tree2Tail242) := level_nil H _ _
  have step3 : (eval H (runLevel 5 [(6,reply1070),(7,reply1071)] tree2Tail242)).2 = some ([(3,reply1075)],tree2Tail242) := by
    exact level_pair H 4 6 7 reply1070 reply1071 reply1075 [] tree2Tail242 ([],tree2Tail242) (by constructor <;> omega) (by change H request1075 = reply1075; exact recorded_answer1075 H h) step4
  have step2 : (eval H (runLevel 6 [(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)] tree2Tail242)).2 = some ([(2,reply1074),(3,reply1075)],tree2Tail242) := by
    exact level_pair H 5 4 5 reply1068 reply1069 reply1074 [(6,reply1070),(7,reply1071)] tree2Tail242 ([(3,reply1075)],tree2Tail242) (by constructor <;> omega) (by change H request1074 = reply1074; exact recorded_answer1074 H h) step3
  have step1 : (eval H (runLevel 7 [(2,reply1066),(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)] tree2Tail242)).2 = some ([(1,reply1073),(2,reply1074),(3,reply1075)],tree2Tail242) := by
    exact level_pair H 6 2 3 reply1066 reply1067 reply1073 [(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)] tree2Tail242 ([(2,reply1074),(3,reply1075)],tree2Tail242) (by constructor <;> omega) (by change H request1073 = reply1073; exact recorded_answer1073 H h) step2
  have step0 : (eval H (runLevel 8 [(0,reply1064),(1,reply1065),(2,reply1066),(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)] tree2Tail242)).2 = some ([(0,reply1072),(1,reply1073),(2,reply1074),(3,reply1075)],tree2Tail242) := by
    exact level_pair H 7 0 1 reply1064 reply1065 reply1072 [(2,reply1066),(3,reply1067),(4,reply1068),(5,reply1069),(6,reply1070),(7,reply1071)] tree2Tail242 ([(1,reply1073),(2,reply1074),(3,reply1075)],tree2Tail242) (by constructor <;> omega) (by change H request1072 = reply1072; exact recorded_answer1072 H h) step1
  exact step0
#print axioms tree2Level13_of_recorded
end AspisRefine.Pinned
